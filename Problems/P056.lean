import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.FieldTheory.Finite.Extension

/-!
# P056: When do additive NMDS codes outgrow dually AMDS codes?

Source: arXiv 2612.27234, §6, p. 23 (the question following Example 5.13).

Setting: `F = GF(q)`, `K = GF(q^m)` (any finite field extension of `F` of degree `m`).
An additive code of length `n` is an `F`-subspace of `Kⁿ = Fin n → K`; its dimension `k`
is its `F`-dimension.  We define the generalized Hamming weights `d_r`, the generalized
Singleton defect `Δ_r = n - ⌊(k - r)/m⌋ - d_r`, the trace dual, and the AMDS, dually AMDS
and NMDS classes directly from these definitions (not via the kernel characterisation used
in the proof).
-/

namespace P056

open Module

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- Support of an `F`-subspace `D ⊆ Kⁿ`: the coordinates where some word of `D` is nonzero
(the union of the supports of its words). -/
def subspaceSupport {n : ℕ} (D : Submodule F (Fin n → K)) : Set (Fin n) :=
  {i | ∃ x ∈ D, x i ≠ 0}

/-- The `r`-th generalized Hamming weight `d_r(C)`: the smallest support size of an
`r`-dimensional `F`-subspace of `C`.  (`d_1` is the minimum nonzero weight.) -/
noncomputable def genWeight {n : ℕ} (C : Submodule F (Fin n → K)) (r : ℕ) : ℕ :=
  sInf {s | ∃ D : Submodule F (Fin n → K), D ≤ C ∧ finrank F D = r ∧
    (subspaceSupport F K D).ncard = s}

/-- Generalized Singleton defect `Δ_r = n - ⌊(k - r)/m⌋ - d_r`, with `k = dim_F C`,
`m = [K : F]`, computed in `ℤ`. -/
noncomputable def defect {n : ℕ} (C : Submodule F (Fin n → K)) (r : ℕ) : ℤ :=
  (n : ℤ) - (((finrank F C - r) / finrank F K : ℕ) : ℤ) - (genWeight F K C r : ℤ)

/-- The `F`-linear functional `y ↦ Tr_{K/F}(∑ᵢ xᵢ yᵢ)`. -/
noncomputable def traceForm {n : ℕ} (x : Fin n → K) : (Fin n → K) →ₗ[F] F :=
  (Algebra.trace F K).comp (∑ i, (LinearMap.mulLeft F (x i)).comp (LinearMap.proj i))

/-- The trace dual of `C`: all `y ∈ Kⁿ` with `Tr_{K/F}(∑ᵢ xᵢ yᵢ) = 0` for every `x ∈ C`. -/
noncomputable def traceDual {n : ℕ} (C : Submodule F (Fin n → K)) :
    Submodule F (Fin n → K) :=
  ⨅ x ∈ C, LinearMap.ker (traceForm F K x)

/-- Almost MDS: `Δ₁ = 1`. -/
def IsAMDS {n : ℕ} (C : Submodule F (Fin n → K)) : Prop :=
  defect F K C 1 = 1

/-- Dually AMDS: `C` and its trace dual are both AMDS (each with its own dimension). -/
def IsDuallyAMDS {n : ℕ} (C : Submodule F (Fin n → K)) : Prop :=
  IsAMDS F K C ∧ IsAMDS F K (traceDual F K C)

/-- Near MDS (Definition 4.1): `Δ₁ = 1` and `Δ_{m+1} = 0`. -/
def IsNMDS {n : ℕ} (C : Submodule F (Fin n → K)) : Prop :=
  defect F K C 1 = 1 ∧ defect F K C (finrank F K + 1) = 0

/-- Lengths `n` admitting an `F`-dimension-`k` NMDS additive code in `Kⁿ`. -/
def nmdsLengths (k : ℕ) : Set ℕ :=
  {n | ∃ C : Submodule F (Fin n → K), finrank F C = k ∧ IsNMDS F K C}

/-- Lengths `n` admitting an `F`-dimension-`k` dually AMDS additive code in `Kⁿ`. -/
def daLengths (k : ℕ) : Set ℕ :=
  {n | ∃ C : Submodule F (Fin n → K), finrank F C = k ∧ IsDuallyAMDS F K C}

/-- The counting bound `B = ⌊2(q^k - 1)/(q^r - 1)⌋`. -/
def boundB (q k r : ℕ) : ℕ := 2 * (q ^ k - 1) / (q ^ r - 1)

/-- The dual counting bound `U = ⌊(2(q^k - 1) - (q - 1) q^r)/(q^r - 1)⌋`. -/
def boundU (q k r : ℕ) : ℕ := (2 * (q ^ k - 1) - (q - 1) * q ^ r) / (q ^ r - 1)

/-! ## Basic facts about supports and generalized weights

Groundwork that the remaining formalisation will need.  Everything here is proved. -/

section Basic

variable {n r : ℕ}

/-- The support of a subspace is a set in the finite type `Fin n`, hence finite. -/
theorem subspaceSupport_finite (D : Submodule F (Fin n → K)) :
    (subspaceSupport F K D).Finite :=
  Set.toFinite _

theorem subspaceSupport_mono {D E : Submodule F (Fin n → K)} (h : D ≤ E) :
    subspaceSupport F K D ⊆ subspaceSupport F K E := by
  rintro i ⟨x, hx, hx0⟩
  exact ⟨x, h hx, hx0⟩

/-- Every coordinate at which some word of `D` is nonzero lies in the support. -/
theorem mem_subspaceSupport {D : Submodule F (Fin n → K)} {x : Fin n → K} (hx : x ∈ D)
    {i : Fin n} (hi : x i ≠ 0) : i ∈ subspaceSupport F K D :=
  ⟨x, hx, hi⟩

/-- A nonzero subspace of `Kⁿ` has nonempty support. -/
theorem subspaceSupport_nonempty {D : Submodule F (Fin n → K)} (h : D ≠ ⊥) :
    (subspaceSupport F K D).Nonempty := by
  obtain ⟨x, hxD, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (funext hcon)
  exact ⟨i, x, hxD, hi⟩

/-- Upper bound for `d_r`: any `r`-dimensional subspace of `C` witnesses it. -/
theorem genWeight_le_of_mem {C D : Submodule F (Fin n → K)} (hDC : D ≤ C)
    (hD : finrank F D = r) : genWeight F K C r ≤ (subspaceSupport F K D).ncard :=
  Nat.sInf_le ⟨D, hDC, hD, rfl⟩

/-- Lower bound for `d_r`: if every `r`-dimensional subspace of `C` has support of size at
least `b`, and some `r`-dimensional subspace exists, then `b ≤ d_r(C)`. -/
theorem le_genWeight {C : Submodule F (Fin n → K)} {b : ℕ}
    (h : ∀ D : Submodule F (Fin n → K), D ≤ C → finrank F D = r →
      b ≤ (subspaceSupport F K D).ncard) :
    b ≤ genWeight F K C r ∨ genWeight F K C r = 0 := by
  rcases Set.eq_empty_or_nonempty
      {s | ∃ D : Submodule F (Fin n → K), D ≤ C ∧ finrank F D = r ∧
        (subspaceSupport F K D).ncard = s} with he | hne
  · right
    simp [genWeight, he]
  · left
    obtain ⟨s, D, hDC, hD, hs⟩ := hne
    refine le_csInf ⟨s, ⟨D, hDC, hD, hs⟩⟩ ?_
    rintro t ⟨E, hEC, hE, rfl⟩
    exact h E hEC hE

/-- For `r ≥ 1` every competitor has support of size at least one, so `d_r ≥ 1` as soon as
a competitor exists. -/
theorem one_le_ncard_subspaceSupport {D : Submodule F (Fin n → K)} (hD : finrank F D = r)
    (hr : 1 ≤ r) : 1 ≤ (subspaceSupport F K D).ncard := by
  have hbot : D ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hD
    omega
  exact (Set.ncard_pos (subspaceSupport_finite F K D)).2 (subspaceSupport_nonempty F K hbot)

/-- Counting zero coordinates gives the complementary weight of a line. -/
theorem line_count (x : Fin n → K) :
    (subspaceSupport F K (F ∙ x)).ncard + ({i | x i = 0} : Set (Fin n)).ncard = n := by
  have he : {i | x i = 0} = (subspaceSupport F K (F ∙ x))ᶜ := by
    ext i
    constructor
    · intro hi
      change x i = 0 at hi
      rintro ⟨y, hy, hne⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact hne (by simp [hi])
    · intro hi
      by_contra hn
      exact hi ⟨x, Submodule.mem_span_singleton_self x, hn⟩
  rw [he, Set.ncard_add_ncard_compl]
  simp

/-- If `C` contains a nonzero word supported on a single coordinate, then `d₁(C) = 1`. -/
theorem genWeight_one_eq_one (C : Submodule F (Fin n → K)) {i : Fin n} {y : Fin n → K}
    (hy : y ∈ C) (hy0 : y ≠ 0) (hsupp : ∀ j, j ≠ i → y j = 0) :
    genWeight F K C 1 = 1 := by
  have hspan : finrank F (F ∙ y) = 1 := finrank_span_singleton hy0
  have hsub : F ∙ y ≤ C := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have hle1 : subspaceSupport F K (F ∙ y) ⊆ {i} := by
    rintro j ⟨z, hz, hz0⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    by_contra hji
    exact hz0 (by simp [hsupp j hji])
  have hcard : (subspaceSupport F K (F ∙ y)).ncard ≤ 1 := by
    simpa using Set.ncard_le_ncard hle1 (Set.finite_singleton i)
  have hub : genWeight F K C 1 ≤ 1 :=
    le_trans (genWeight_le_of_mem F K hsub hspan) hcard
  have hne : genWeight F K C 1 ≠ 0 := by
    intro h
    rcases Nat.sInf_eq_zero.mp h with hmem | hempty
    · obtain ⟨D, -, hD, hDcard⟩ := hmem
      have := one_le_ncard_subspaceSupport F K hD le_rfl
      omega
    · have hmem : (subspaceSupport F K (F ∙ y)).ncard ∈ {s | ∃ D : Submodule F (Fin n → K),
          D ≤ C ∧ finrank F D = 1 ∧ (subspaceSupport F K D).ncard = s} :=
        ⟨F ∙ y, hsub, hspan, rfl⟩
      rw [hempty] at hmem
      exact hmem
  omega

theorem amds_iff_zeros {m : ℕ} (C : Submodule F (Fin n → K))
    (hm : finrank F K = m) (hc : finrank F C = m + r)
    (hr : 1 ≤ r) (hlt : r < m) :
    IsAMDS F K C ↔
      (∀ x ∈ C, x ≠ 0 → ({i | x i = 0} : Set (Fin n)).ncard ≤ 2) ∧
      ∃ x ∈ C, x ≠ 0 ∧ ({i | x i = 0} : Set (Fin n)).ncard = 2 := by
  have hd : (m + r - 1) / m = 1 := by
    apply Nat.div_eq_of_lt_le <;> omega
  unfold IsAMDS defect
  rw [hm, hc, hd]
  have line (x : Fin n → K) (hx : x ∈ C) (hn : x ≠ 0) :
      genWeight F K C 1 + ({i | x i = 0} : Set (Fin n)).ncard ≤ n := by
    have h := genWeight_le_of_mem F K ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      (finrank_span_singleton hn)
    have := line_count F K x
    omega
  have hb : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hc
    omega
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hex : {s | ∃ D : Submodule F (Fin n → K), D ≤ C ∧ finrank F D = 1 ∧
      (subspaceSupport F K D).ncard = s}.Nonempty :=
    ⟨_, F ∙ x, (Submodule.span_singleton_le_iff_mem _ _).mpr hx, finrank_span_singleton hn, rfl⟩
  obtain ⟨D, hDC, hD, hmin⟩ := Nat.sInf_mem hex
  change (subspaceSupport F K D).ncard = genWeight F K C 1 at hmin
  have hDb : D ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hD
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDb
  have hsub : F ∙ y ≤ D := (Submodule.span_singleton_le_iff_mem _ _).mpr hy
  have hs := Set.ncard_le_ncard (subspaceSupport_mono F K hsub)
  have := line_count F K y
  constructor
  · intro h
    refine ⟨fun z hz hz0 => ?_, y, hDC hy, hy0, ?_⟩
    · have := line z hz hz0
      omega
    · have := line y (hDC hy) hy0
      omega
  · rintro ⟨hall, z, hz, hz0, he⟩
    have := hall y (hDC hy) hy0
    have := line z hz hz0
    omega

end Basic

/-! ## The trace pairing

The pairing `(x, y) ↦ Tr_{K/F}(∑ᵢ xᵢ yᵢ)` on `Kⁿ` is a nondegenerate `F`-bilinear form,
because `K/F` is a separable extension (both fields being finite, hence perfect).  This
gives the dimension of the trace dual and the existence of nonzero trace annihilators of
proper `F`-subspaces of `K`, the two facts needed for the dual half of Lemma 1. -/

section TracePairing

variable {n : ℕ}

theorem traceForm_apply (x y : Fin n → K) :
    traceForm F K x y = Algebra.trace F K (∑ i, x i * y i) := by
  simp [traceForm, LinearMap.sum_apply]

/-- The trace pairing of `Kⁿ`, as an `F`-linear map into the `F`-dual of `Kⁿ`. -/
noncomputable def tracePairing (n : ℕ) :
    (Fin n → K) →ₗ[F] Module.Dual F (Fin n → K) where
  toFun x := traceForm F K x
  map_add' x x' := by
    refine LinearMap.ext fun y => ?_
    simp [traceForm_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    refine LinearMap.ext fun y => ?_
    simp [traceForm_apply, Finset.mul_sum]

@[simp] theorem tracePairing_apply (x y : Fin n → K) :
    tracePairing F K n x y = Algebra.trace F K (∑ i, x i * y i) := by
  simp [tracePairing, traceForm_apply]

variable [FiniteDimensional F K] [Algebra.IsSeparable F K]

theorem tracePairing_injective : Function.Injective (tracePairing F K n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx' : ∀ y, tracePairing F K n x y = 0 := fun y => by
    rw [LinearMap.mem_ker] at hx; simp [hx]
  funext i
  refine (traceForm_nondegenerate F K).1 (x i) fun c => ?_
  have := hx' (Pi.single i c)
  rwa [tracePairing_apply, Finset.sum_eq_single i (fun j _ hj => by
    simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same] at this

theorem tracePairing_surjective : Function.Surjective (tracePairing F K n) := by
  have hfin : Module.finrank F (Module.Dual F (Fin n → K)) = Module.finrank F (Fin n → K) :=
    Subspace.dual_finrank_eq
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mp
    (tracePairing_injective F K)

/-- Membership in the trace dual, unfolded. -/
theorem mem_traceDual {C : Submodule F (Fin n → K)} {y : Fin n → K} :
    y ∈ traceDual F K C ↔ ∀ x ∈ C, Algebra.trace F K (∑ i, x i * y i) = 0 := by
  simp [traceDual, Submodule.mem_iInf, LinearMap.mem_ker, traceForm_apply]

/-- The trace dual has the expected dimension: `dim C + dim Cᵀ = n·m`. -/
theorem finrank_traceDual_add (C : Submodule F (Fin n → K)) :
    Module.finrank F (traceDual F K C) + Module.finrank F C = n * Module.finrank F K := by
  classical
  set Φ : (Fin n → K) →ₗ[F] Module.Dual F C := C.dualRestrict.comp (tracePairing F K n) with hΦ
  have hker : LinearMap.ker Φ = traceDual F K C := by
    ext y
    simp only [hΦ, LinearMap.mem_ker, LinearMap.comp_apply, mem_traceDual]
    constructor
    · intro h x hx
      have := congrFun (congrArg (fun f : Module.Dual F C => f.toFun) h) ⟨x, hx⟩
      simpa [Submodule.dualRestrict_apply, mul_comm] using this
    · intro h
      ext x
      simpa [Submodule.dualRestrict_apply, mul_comm] using h x.val x.property
  have hsurj : Function.Surjective Φ :=
    (Subspace.dualRestrict_surjective (W := C)).comp (tracePairing_surjective F K)
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h := Φ.finrank_range_add_finrank_ker
  have hpi : Module.finrank F (Fin n → K) = n * Module.finrank F K := by
    rw [Module.finrank_pi_fintype F]
    simp [mul_comm]
  rw [hker, hrange, finrank_top, Subspace.dual_finrank_eq, hpi] at h
  omega

/-- A proper `F`-subspace of `K` has a nonzero trace annihilator. -/
theorem exists_trace_annihilator (A : Submodule F K)
    (h : Module.finrank F A < Module.finrank F K) :
    ∃ y : K, y ≠ 0 ∧ ∀ a ∈ A, Algebra.trace F K (a * y) = 0 := by
  set g : K →ₗ[F] Module.Dual F A := A.dualRestrict.comp (Algebra.traceForm F K) with hg
  have hr : Module.finrank F (LinearMap.range g) ≤ Module.finrank F A := by
    refine le_trans (LinearMap.range g).finrank_le ?_
    exact le_of_eq Subspace.dual_finrank_eq
  have hrn := g.finrank_range_add_finrank_ker
  have hk : 0 < Module.finrank F (LinearMap.ker g) := by omega
  have hbot : LinearMap.ker g ≠ ⊥ := by
    intro hb
    rw [hb] at hk
    simp at hk
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  refine ⟨y, hy0, fun a ha => ?_⟩
  have := congrFun (congrArg (fun f : Module.Dual F A => f.toFun) (LinearMap.mem_ker.mp hy))
    ⟨a, ha⟩
  simpa [hg, Submodule.dualRestrict_apply, Algebra.traceForm_apply, mul_comm] using this

end TracePairing


/-! ## The counting bound (Lemma 2) -/

/-- The `i`-th coordinate map of a code, as an `F`-linear map `C → K`.  Its kernel is the
`i`-th subspace of the list in Lemma 1. -/
def coordMap {n : ℕ} (C : Submodule F (Fin n → K)) (i : Fin n) : C →ₗ[F] K :=
  (LinearMap.proj i).comp C.subtype

@[simp] theorem coordMap_apply {n : ℕ} (C : Submodule F (Fin n → K)) (i : Fin n) (x : C) :
    coordMap F K C i x = x.val i := rfl

/-- Rank-nullity for a coordinate map: since the image sits inside `K`, the kernel has
dimension at least `k - m = r`. -/
theorem r_le_finrank_coordKer [FiniteDimensional F K] {m r n : ℕ} (hm : finrank F K = m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r) (i : Fin n) :
    r ≤ finrank F (LinearMap.ker (coordMap F K C i)) := by
  have hd := (coordMap F K C i).finrank_range_add_finrank_ker
  have he := (LinearMap.range (coordMap F K C i)).finrank_le
  rw [hm] at he
  rw [hc] at hd
  omega

/- The counting bound behind Lemma 2: in an AMDS code of dimension `m + r` every nonzero
message lies in at most two coordinate kernels, so the kernel sizes (minus the zero vector)
sum to at most `2(q^k - 1)`.  The weights `w i` are any lower bounds for the kernel
dimensions. -/
open Finset in
theorem amds_count [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hr : 1 ≤ r) (hlt : r < m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r) (ha : IsAMDS F K C)
    (w : Fin n → ℕ) (hw : ∀ i, w i ≤ finrank F (LinearMap.ker (coordMap F K C i))) :
    ∑ i, (Nat.card F ^ w i - 1) ≤ 2 * (Nat.card F ^ (m + r) - 1) := by
  classical
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite C
  let S := (univ : Finset C).erase 0
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have lower (i : Fin n) :
      Fintype.card F ^ w i - 1 ≤ ∑ x ∈ S, if x.val i = 0 then 1 else (0 : ℕ) := by
    letI := Fintype.ofFinite (LinearMap.ker (coordMap F K C i))
    have hp := Nat.pow_le_pow_right hq.le (hw i)
    rw [← Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (coordMap F K C i))] at hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    refine le_trans (Nat.sub_le_sub_right hp 1) ?_
    rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : LinearMap.ker (coordMap F K C i)))]
    apply card_le_card_of_injOn (fun x => x.val)
    · intro x hx
      have hn := (mem_erase.mp hx).1
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hn (Subtype.ext h), mem_univ _⟩, x.property⟩
    · exact Subtype.val_injective.injOn
  have upper (x : C) (hx : x ∈ S) :
      (∑ i, if x.val i = 0 then 1 else (0 : ℕ)) ≤ 2 := by
    have h := ((amds_iff_zeros F K C hm hc hr hlt).mp ha).1 x.val x.property
      (fun e => (mem_erase.mp hx).1 (Subtype.ext e))
    rw [Set.ncard_eq_toFinset_card'] at h
    simpa [← Finset.sum_filter] using h
  have h := sum_le_sum (s := univ) (fun i _ => lower i)
  rw [sum_comm] at h
  have ht := h.trans (sum_le_sum upper)
  simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, S,
    card_erase_of_mem (mem_univ _), Module.card_eq_pow_finrank (K := F) (V := C), hc] at ht
  rw [Nat.card_eq_fintype_card, mul_comm 2]
  exact ht

theorem amds_bound [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hr : 1 ≤ r) (hlt : r < m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r)
    (ha : IsAMDS F K C) : n ≤ boundB (Nat.card F) (m+r) r := by
  have hq : 1 < Nat.card F := by
    letI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h := amds_count F K hm hr hlt C hc ha (fun _ => r)
    (fun i => r_le_finrank_coordKer F K hm C hc i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  unfold boundB
  rw [Nat.le_div_iff_mul_le (by have := Nat.one_lt_pow (by omega : r ≠ 0) hq; omega)]
  exact h

/-- An AMDS code of dimension `m + r` has length at least three (`d₁ = n - 2 ≥ 1`). -/
theorem three_le_of_amds [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hr : 1 ≤ r) (hlt : r < m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r)
    (ha : IsAMDS F K C) : 3 ≤ n := by
  have hdiv : (m + r - 1) / m = 1 := by apply Nat.div_eq_of_lt_le <;> omega
  have hb : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hc
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hex : {s | ∃ D : Submodule F (Fin n → K), D ≤ C ∧ finrank F D = 1 ∧
      (subspaceSupport F K D).ncard = s}.Nonempty :=
    ⟨_, F ∙ x, (Submodule.span_singleton_le_iff_mem _ _).mpr hx, finrank_span_singleton hx0, rfl⟩
  obtain ⟨D, hDC, hD, hmin⟩ := Nat.sInf_mem hex
  change (subspaceSupport F K D).ncard = genWeight F K C 1 at hmin
  have h1 : 1 ≤ genWeight F K C 1 := by
    rw [← hmin]
    exact one_le_ncard_subspaceSupport F K hD le_rfl
  unfold IsAMDS defect at ha
  rw [hm, hc, hdiv] at ha
  omega

/-- Dual half of Lemma 1: if the trace dual of a dimension-`m + r` code is AMDS, then it
has a weight-one word, so some coordinate image is a proper subspace of `K` and the
corresponding kernel has dimension at least `r + 1`. -/
theorem exists_big_coordKer [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hr : 1 ≤ r) (hlt : r < m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r) (hn : 2 ≤ n)
    (hdual : IsAMDS F K (traceDual F K C)) :
    ∃ i : Fin n, r + 1 ≤ finrank F (LinearMap.ker (coordMap F K C i)) := by
  classical
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 2 := ⟨n - 2, by omega⟩
  have hnm : (p + 2) * m = p * m + 2 * m := by ring
  have hp1 : (p + 1) * m = p * m + m := by ring
  -- the dual has dimension `nm - k`
  have hfr : finrank F (traceDual F K C) = p * m + (m - r) := by
    have h := finrank_traceDual_add F K C
    rw [hc, hm, hnm] at h
    omega
  have hdiv : (p * m + (m - r) - 1) / m = p := by
    apply Nat.div_eq_of_lt_le <;> omega
  -- hence its minimum distance is one
  have hd1 : genWeight F K (traceDual F K C) 1 = 1 := by
    unfold IsAMDS defect at hdual
    rw [hfr, hm, hdiv] at hdual
    push_cast at hdual
    omega
  -- extract a weight-one dual word
  have hne : {s | ∃ D : Submodule F (Fin (p + 2) → K), D ≤ traceDual F K C ∧
      finrank F D = 1 ∧ (subspaceSupport F K D).ncard = s}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [genWeight, hcon] at hd1
    simp at hd1
  have hmem := Nat.sInf_mem hne
  rw [show sInf _ = genWeight F K (traceDual F K C) 1 from rfl, hd1] at hmem
  obtain ⟨D, hDC, hD1, hDs⟩ := hmem
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp hDs
  have hDb : D ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hD1
    omega
  obtain ⟨y, hyD, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hDb
  have hzero : ∀ j, j ≠ i → y j = 0 := by
    intro j hj
    by_contra h
    have hmemj : j ∈ subspaceSupport F K D := ⟨y, hyD, h⟩
    rw [hi] at hmemj
    exact hj hmemj
  have hyi : y i ≠ 0 := by
    intro h
    refine hy0 (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj; exact h
    · exact hzero j hj
  have hann : ∀ x ∈ C, Algebra.trace F K (x i * y i) = 0 := by
    intro x hx
    have h := (mem_traceDual F K).mp (hDC hyD) x hx
    rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hzero j hj]) (by simp)] at h
  -- the coordinate image lies in the kernel of a nonzero functional on `K`
  set φ := Algebra.traceForm F K (y i) with hφdef
  have hsub : LinearMap.range (coordMap F K C i) ≤ LinearMap.ker φ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, hφdef, Algebra.traceForm_apply, coordMap_apply, mul_comm]
    exact hann x.val x.property
  have hφne : LinearMap.range φ ≠ ⊥ := by
    intro h
    refine hyi ((traceForm_nondegenerate F K).1 (y i) fun c => ?_)
    have hc' : φ c ∈ LinearMap.range φ := ⟨c, rfl⟩
    rw [h, Submodule.mem_bot] at hc'
    exact hc'
  have hker : finrank F (LinearMap.ker φ) = m - 1 := by
    have h1 := φ.finrank_range_add_finrank_ker
    have htop : LinearMap.range φ = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hφne
    rw [htop, finrank_top, finrank_self, hm] at h1
    omega
  have hle : finrank F (LinearMap.range (coordMap F K C i)) ≤ m - 1 := by
    rw [← hker]
    exact Submodule.finrank_mono hsub
  have hd := (coordMap F K C i).finrank_range_add_finrank_ker
  rw [hc] at hd
  exact ⟨i, by omega⟩

/-- Lemma 2's dual bound: a dually AMDS code of dimension `m + r` has length at most `U`. -/
theorem da_bound [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hr : 1 ≤ r) (hlt : r < m)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r)
    (ha : IsDuallyAMDS F K C) : n ≤ boundU (Nat.card F) (m+r) r := by
  classical
  have hq : 1 < Nat.card F := by
    letI := Fintype.ofFinite F
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have h3 := three_le_of_amds F K hm hr hlt C hc ha.1
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i0, hi0⟩ := exists_big_coordKer F K hm hr hlt C hc (by omega) ha.2
  set w : Fin (t + 1) → ℕ := fun i => if i = i0 then r + 1 else r with hwdef
  have hw : ∀ i, w i ≤ finrank F (LinearMap.ker (coordMap F K C i)) := by
    intro i
    by_cases h : i = i0
    · subst h; simpa [hwdef] using hi0
    · simpa [hwdef, h] using r_le_finrank_coordKer F K hm C hc i
  have h := amds_count F K hm hr hlt C hc ha.1 w hw
  -- split off the big coordinate
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h
  have hrest : ∑ i ∈ (Finset.univ : Finset (Fin (t + 1))).erase i0, (Nat.card F ^ w i - 1)
      = t * (Nat.card F ^ r - 1) := by
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [show w i = r from by simp [hwdef, (Finset.mem_erase.mp hi).1]]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
  rw [hrest, show w i0 = r + 1 from by simp [hwdef]] at h
  -- arithmetic: `q^(r+1) - 1 = (q^r - 1) + (q-1)q^r` and `n(q^r-1) = (n-1)(q^r-1) + (q^r-1)`
  have hq1 : 1 ≤ Nat.card F ^ r := Nat.one_le_pow _ _ (by omega)
  have hpow : Nat.card F ^ (r + 1) = Nat.card F * Nat.card F ^ r := by rw [pow_succ]; ring
  have hsub : (Nat.card F - 1) * Nat.card F ^ r
      = Nat.card F * Nat.card F ^ r - Nat.card F ^ r := by rw [Nat.sub_mul, one_mul]
  have hdist : (t + 1) * (Nat.card F ^ r - 1)
      = t * (Nat.card F ^ r - 1) + (Nat.card F ^ r - 1) := by ring
  have hqq : Nat.card F ^ r ≤ Nat.card F * Nat.card F ^ r :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold boundU
  rw [Nat.le_div_iff_mul_le (by have := Nat.one_lt_pow (by omega : r ≠ 0) hq; omega)]
  rw [hpow] at h
  omega

theorem small_space {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {d : ℕ} (h : d ≤ finrank F V) : ∃ A : Submodule F V, finrank F A = d := by
  let e := Fin.castLEEmb h
  have hi := (Module.finBasis F V).linearIndependent.comp e e.injective
  exact ⟨_, (finrank_span_eq_card hi).trans (Fintype.card_fin d)⟩

/-- Lemma 2's witness, in Lean: the length-3 code `{(a, x, x) : a ∈ A, x ∈ K}` with
`A ≤ K` of `F`-dimension `r`.  Its coordinate kernels have dimensions `m, r, r`, so by
Lemma 1 it is both NMDS and dually AMDS. -/
theorem good_three [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m)
    (hr : 1 ≤ r) (hlt : r < m) :
    ∃ C : Submodule F (Fin 3 → K), finrank F C = m + r ∧ IsAMDS F K C ∧
      defect F K C (finrank F K + 1) = 0 ∧ IsAMDS F K (traceDual F K C) := by
  classical
  obtain ⟨A, hA⟩ := small_space F (V := K) (d := r) (by omega)
  let f : (K × A) →ₗ[F] (Fin 3 → K) :=
    LinearMap.pi fun i => if i = 0 then A.subtype.comp (LinearMap.snd _ _ _)
      else LinearMap.fst _ _ _
  have fi : Function.Injective f := by
    intro x y h
    exact Prod.ext (show x.1 = y.1 from congrFun h 1)
      (Subtype.ext (show x.2.val = y.2.val from congrFun h 0))
  let C := LinearMap.range f
  have hc : finrank F C = m+r := by
    rw [LinearMap.finrank_range_of_inj fi, Module.finrank_prod, hm, hA]
  refine ⟨C, hc, ?_, ?_, ?_⟩
  · apply (amds_iff_zeros F K C hm hc hr hlt).mpr
    constructor
    · intro x hx hn
      have := line_count F K x
      have := one_le_ncard_subspaceSupport F K (finrank_span_singleton hn) le_rfl
      omega
    · obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show A ≠ ⊥ by intro h; rw [h, finrank_bot] at hA; omega)
      let x := f (0, ⟨a, ha⟩)
      have hx (i : Fin 3) : x i = if i = 0 then a else 0 := by
        by_cases h : i = 0 <;> simp [x, f, h]
      refine ⟨x, ⟨_, rfl⟩, fun e => hn (by simpa [hx] using congrFun e 0), ?_⟩
      have he : {i | x i = 0} = ({0} : Set (Fin 3))ᶜ := by ext i; simp [hx, hn]
      rw [he, Set.ncard_compl]
      simp
  · obtain ⟨B, hB⟩ := small_space F (V := C) (d := m+1) (by omega)
    have hex : {s | ∃ D : Submodule F (Fin 3 → K), D ≤ C ∧ finrank F D = m+1 ∧
        (subspaceSupport F K D).ncard = s}.Nonempty := by
      refine ⟨_, LinearMap.range (C.subtype.comp B.subtype), ?_, ?_, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact x.val.property
      · refine (LinearMap.finrank_range_of_inj (f := C.subtype.comp B.subtype) ?_).trans hB
        rw [LinearMap.coe_comp]
        exact C.subtype_injective.comp B.subtype_injective
    obtain ⟨D, hDC, hD, hw⟩ := Nat.sInf_mem hex
    change (subspaceSupport F K D).ncard = genWeight F K C (m+1) at hw
    have hs : subspaceSupport F K D = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      by_contra hi
      let g : D →ₗ[F] K := (LinearMap.proj (if i = 0 then 1 else 0)).comp D.subtype
      have hg : Function.Injective g := by
        apply (injective_iff_map_eq_zero g).mpr
        intro x hx
        have hz : x.val i = 0 := by by_contra h; exact hi ⟨_, x.property, h⟩
        change x.val (if i = 0 then 1 else 0) = 0 at hx
        apply Subtype.ext
        change x.val = 0
        obtain ⟨y, hy⟩ := hDC x.property
        rw [← hy] at hz hx ⊢
        ext j
        by_cases h : i = 0 <;> by_cases hj : j = 0 <;>
          simp_all only [f, LinearMap.pi_apply, h, hj, if_true, if_false,
            LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.fst_apply,
            Submodule.subtype_apply, Pi.zero_apply, one_ne_zero]
      have := LinearMap.finrank_le_finrank_of_injective hg
      omega
    rw [hs, Set.ncard_univ] at hw
    simp at hw
    unfold defect
    rw [hm, hc, Nat.div_eq_of_lt (show m+r-(m+1) < m by omega)]
    omega
  · -- the trace dual is AMDS: it has dimension `2m - r` and minimum distance one, the
    -- latter because the image `A` of the first coordinate is a proper subspace of `K`.
    obtain ⟨y0, hy0, hann⟩ := exists_trace_annihilator F K A (by rw [hA, hm]; omega)
    set y : Fin 3 → K := Pi.single 0 y0 with hydef
    have hzero : ∀ j : Fin 3, j ≠ 0 → y j = 0 := fun j hj => by
      simp [hydef, Pi.single_eq_of_ne hj]
    have hyne : y ≠ 0 := fun h => hy0 (by simpa [hydef] using congrFun h 0)
    have hymem : y ∈ traceDual F K C := by
      rw [mem_traceDual]
      rintro x ⟨v, rfl⟩
      have h0 : f v 0 = v.2.val := by simp [f]
      have hsum : ∑ i, f v i * y i = v.2.val * y0 := by
        rw [Finset.sum_eq_single 0]
        · rw [h0]; simp [hydef]
        · intro j _ hj; simp [hzero j hj]
        · simp
      rw [hsum]
      exact hann v.2.val v.2.property
    have hd1 : genWeight F K (traceDual F K C) 1 = 1 :=
      genWeight_one_eq_one F K _ hymem hyne hzero
    have hfr : finrank F (traceDual F K C) = 2 * m - r := by
      have h := finrank_traceDual_add F K C
      rw [hc, hm] at h
      omega
    have hdiv : (2 * m - r - 1) / m = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    unfold IsAMDS defect
    rw [hfr, hd1, hm, hdiv]
    norm_num

theorem nmds_three [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m)
    (hr : 1 ≤ r) (hlt : r < m) : 3 ∈ nmdsLengths F K (m+r) := by
  obtain ⟨C, hc, h1, h2, -⟩ := good_three F K hm hr hlt
  exact ⟨C, hc, h1, h2⟩

theorem da_three [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m)
    (hr : 1 ≤ r) (hlt : r < m) : 3 ∈ daLengths F K (m+r) := by
  obtain ⟨C, hc, h1, -, h3⟩ := good_three F K hm hr hlt
  exact ⟨C, hc, h1, h3⟩

/-! ## Constructions from kernel lists, the partition lemma, and the binary obstruction

Lemma 1 (constructive direction), Lemma 3, Lemma 5 and Lemma 6 of `proof.md`. -/

open Module

section Lists

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Dimension of the trace dual of a code of dimension `m + r` and the associated floor. -/
theorem dual_finrank [Finite F] [Finite K] {m r n : ℕ} (hm : finrank F K = m) (hlt : r < m)
    (hn : 2 ≤ n) (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r) :
    finrank F (traceDual F K C) = (n - 2) * m + (m - r) ∧
      ((n - 2) * m + (m - r) - 1) / m = n - 2 := by
  have hd := finrank_traceDual_add F K C
  rw [hm, hc] at hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : (2 + t) * m = t * m + 2 * m := by ring
  have e2 : 2 + t - 2 = t := by omega
  rw [e2]
  constructor
  · omega
  · apply Nat.div_eq_of_lt_le
    · omega
    · have : (t + 1) * m = t * m + m := by ring
      omega

/-- A weight-one word in the trace dual makes the dual AMDS. -/
theorem dual_amds_of_word [Finite F] [Finite K] {m r n : ℕ}
    (hm : finrank F K = m) (hlt : r < m) (hn : 2 ≤ n)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r)
    (i : Fin n) (y : K) (hy : y ≠ 0) (h : ∀ x ∈ C, Algebra.trace F K (x i * y) = 0) :
    IsAMDS F K (traceDual F K C) := by
  classical
  obtain ⟨hfin, hq⟩ := dual_finrank hm hlt hn C hc
  have hw : genWeight F K (traceDual F K C) 1 = 1 := by
    refine genWeight_one_eq_one F K _ (i := i) (y := Pi.single i y) ?_ ?_ ?_
    · rw [mem_traceDual]
      intro x hx
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same]
      exact h x hx
    · intro e
      exact hy (by simpa using congrFun e i)
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  unfold IsAMDS defect
  rw [hw, hm, hfin, hq]
  omega

/-- Every finite-dimensional space of codimension at most `[K : F]` is a kernel of a map to `K`. -/
theorem exists_ker_eq [FiniteDimensional F K] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (W : Submodule F V)
    (h : finrank F V ≤ finrank F W + finrank F K) :
    ∃ g : V →ₗ[F] K, LinearMap.ker g = W := by
  have hq : finrank F (V ⧸ W) ≤ finrank F K := by
    have := W.finrank_quotient_add_finrank
    omega
  obtain ⟨A, hA⟩ := small_space F (V := K) hq
  obtain ⟨e⟩ : Nonempty ((V ⧸ W) ≃ₗ[F] A) := ⟨LinearEquiv.ofFinrankEq _ _ hA.symm⟩
  refine ⟨A.subtype.comp (e.toLinearMap.comp W.mkQ), ?_⟩
  ext v
  simp

/-- Lemma 1, constructive direction: a list of kernels gives a code. -/
theorem amds_of_list [Finite F] [Finite K] {m r n : ℕ} (hm : finrank F K = m) (hr : 1 ≤ r)
    (hlt : r < m) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : finrank F V = m + r) (W : Fin n → Submodule F V) (hW : ∀ i, r ≤ finrank F (W i))
    (h2 : ∀ v : V, v ≠ 0 → ({i | v ∈ W i} : Set (Fin n)).ncard ≤ 2)
    (hex : ∃ v : V, v ≠ 0 ∧ ({i | v ∈ W i} : Set (Fin n)).ncard = 2) (hn : 3 ≤ n) :
    ∃ C : Submodule F (Fin n → K), finrank F C = m + r ∧ IsAMDS F K C ∧
      ((∀ i, finrank F (W i) ≤ m) → defect F K C (finrank F K + 1) = 0) ∧
      ((∃ i, r + 1 ≤ finrank F (W i)) → IsAMDS F K (traceDual F K C)) := by
  classical
  have hg : ∀ i, ∃ g : V →ₗ[F] K, LinearMap.ker g = W i := fun i =>
    exists_ker_eq (W i) (by have := hW i; omega)
  choose g hg using hg
  let f : V →ₗ[F] (Fin n → K) := LinearMap.pi g
  have fz : ∀ v i, f v i = 0 ↔ v ∈ W i := fun v i => by
    rw [← hg i]; rfl
  have hzeros : ∀ v, ({i | f v i = 0} : Set (Fin n)) = {i | v ∈ W i} := fun v => by
    ext i; exact fz v i
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    by_contra hne
    have h := h2 v hne
    have hu : ({i | v ∈ W i} : Set (Fin n)) = Set.univ := by
      ext i
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [← fz, hv]; rfl
    rw [hu, Set.ncard_univ] at h
    simp at h
    omega
  let C := LinearMap.range f
  have hc : finrank F C = m + r := by
    rw [LinearMap.finrank_range_of_inj fi, hV]
  refine ⟨C, hc, ?_, ?_, ?_⟩
  · apply (amds_iff_zeros F K C hm hc hr hlt).mpr
    constructor
    · rintro x ⟨v, rfl⟩ hx
      rw [hzeros]
      exact h2 v (fun e => hx (by rw [e, map_zero]))
    · obtain ⟨v, hv, hv2⟩ := hex
      exact ⟨f v, ⟨v, rfl⟩, fun e => hv (fi (by rw [e, map_zero])), by rw [hzeros]; exact hv2⟩
  · intro hle
    obtain ⟨B, hB⟩ := small_space F (V := C) (d := m + 1) (by omega)
    have hex' : {s | ∃ D : Submodule F (Fin n → K), D ≤ C ∧ finrank F D = m + 1 ∧
        (subspaceSupport F K D).ncard = s}.Nonempty := by
      refine ⟨_, LinearMap.range (C.subtype.comp B.subtype), ?_, ?_, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact x.val.property
      · refine (LinearMap.finrank_range_of_inj (f := C.subtype.comp B.subtype) ?_).trans hB
        rw [LinearMap.coe_comp]
        exact C.subtype_injective.comp B.subtype_injective
    obtain ⟨D, hDC, hD, hw⟩ := Nat.sInf_mem hex'
    change (subspaceSupport F K D).ncard = genWeight F K C (m + 1) at hw
    have hs : subspaceSupport F K D = Set.univ := by
      apply Set.eq_univ_of_forall
      intro i
      by_contra hi
      have hsub : D ≤ (W i).map f := by
        intro x hx
        obtain ⟨v, rfl⟩ := hDC hx
        refine ⟨v, ?_, rfl⟩
        rw [SetLike.mem_coe, ← fz]
        by_contra h
        exact hi ⟨_, hx, h⟩
      have h1 := Submodule.finrank_mono hsub
      have h2' := Submodule.finrank_map_le f (W i)
      have := hle i
      omega
    rw [hs, Set.ncard_univ] at hw
    simp at hw
    unfold defect
    rw [hm, hc, Nat.div_eq_of_lt (show m + r - (m + 1) < m by omega)]
    omega
  · rintro ⟨i, hi⟩
    have hrk := (g i).finrank_range_add_finrank_ker
    rw [hg i, hV] at hrk
    obtain ⟨y, hy, hann⟩ := exists_trace_annihilator F K (LinearMap.range (g i)) (by omega)
    refine dual_amds_of_word hm hlt (by omega) C hc i y hy ?_
    rintro x ⟨v, rfl⟩
    exact hann _ ⟨v, rfl⟩

open Classical in
/-- Multiplicity of a vector in a multiset of subspaces. -/
noncomputable def mult {V : Type*} [AddCommGroup V] [Module F V]
    (S : Multiset (Submodule F V)) (v : V) : ℕ :=
  (S.map fun W => if v ∈ W then 1 else 0).sum

theorem mult_add {V : Type*} [AddCommGroup V] [Module F V]
    (S T : Multiset (Submodule F V)) (v : V) : mult (S + T) v = mult S v + mult T v := by
  simp [mult]

theorem mult_singleton {V : Type*} [AddCommGroup V] [Module F V]
    (W : Submodule F V) (v : V) [Decidable (v ∈ W)] :
    mult ({W} : Multiset (Submodule F V)) v = if v ∈ W then 1 else 0 := by
  simp only [mult, Multiset.map_singleton, Multiset.sum_singleton]
  congr

theorem mult_eq_zero {V : Type*} [AddCommGroup V] [Module F V]
    (S : Multiset (Submodule F V)) (v : V) (h : mult S v = 0) : ∀ W ∈ S, v ∉ W := by
  classical
  intro W hW hv
  unfold mult at h
  rw [Multiset.sum_eq_zero_iff] at h
  have := h (if v ∈ W then 1 else 0) (Multiset.mem_map.mpr ⟨W, hW, rfl⟩)
  rw [if_pos hv] at this
  exact one_ne_zero this

theorem mult_map_equiv {V V' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V']
    [Module F V'] (e : V ≃ₗ[F] V') (S : Multiset (Submodule F V)) (v : V') :
    mult (S.map (Submodule.map (e : V →ₗ[F] V'))) v = mult S (e.symm v) := by
  classical
  unfold mult
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro W _
  simp only [Function.comp_apply]
  exact if_congr (Submodule.mem_map_equiv W) rfl rfl

/-- List version of the construction. -/
theorem lengths_of_list [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m) (hr : 1 ≤ r)
    (hlt : r < m) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (hV : finrank F V = m + r) (l : List (Submodule F V)) (hW : ∀ W ∈ l, r ≤ finrank F W)
    (h2 : ∀ v : V, v ≠ 0 → mult (l : Multiset (Submodule F V)) v ≤ 2)
    (hex : ∃ v : V, v ≠ 0 ∧ mult (l : Multiset (Submodule F V)) v = 2) (hn : 3 ≤ l.length) :
    ((∀ W ∈ l, finrank F W ≤ m) → l.length ∈ nmdsLengths F K (m + r)) ∧
    ((∃ W ∈ l, r + 1 ≤ finrank F W) → l.length ∈ daLengths F K (m + r)) := by
  classical
  have key : ∀ v : V, ({i : Fin l.length | v ∈ l[(i : ℕ)]} : Set _).ncard
      = mult (l : Multiset (Submodule F V)) v := by
    intro v
    rw [Set.ncard_eq_toFinset_card']
    simp only [Set.toFinset_setOf, Finset.card_filter]
    rw [Fin.sum_univ_fun_getElem l (fun W => if v ∈ W then 1 else 0)]
    simp [mult]
  obtain ⟨C, hc, hA, hN, hD⟩ := amds_of_list (K := K) hm hr hlt hV
    (fun i : Fin l.length => l[(i : ℕ)]) (fun i => hW _ (List.getElem_mem _))
    (fun v hv => by rw [key]; exact h2 v hv)
    (by obtain ⟨v, hv, h⟩ := hex; exact ⟨v, hv, by rw [key]; exact h⟩) hn
  constructor
  · intro hle
    exact ⟨C, hc, hA, hN (fun i => hle _ (List.getElem_mem _))⟩
  · rintro ⟨W, hWl, hWr⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hWl
    exact ⟨C, hc, hA, hD ⟨⟨i, hi⟩, hWr⟩⟩

/-- Multiset version of the construction. -/
theorem lengths_of_multiset [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m)
    (hr : 1 ≤ r) (hlt : r < m) {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : finrank F V = m + r) (S : Multiset (Submodule F V))
    (hW : ∀ W ∈ S, r ≤ finrank F W)
    (h2 : ∀ v : V, v ≠ 0 → mult S v ≤ 2)
    (hex : ∃ v : V, v ≠ 0 ∧ mult S v = 2) (hn : 3 ≤ Multiset.card S) :
    ((∀ W ∈ S, finrank F W ≤ m) → Multiset.card S ∈ nmdsLengths F K (m + r)) ∧
    ((∃ W ∈ S, r + 1 ≤ finrank F W) → Multiset.card S ∈ daLengths F K (m + r)) := by
  have h := lengths_of_list (K := K) hm hr hlt hV S.toList
    (fun W hW' => hW W (Multiset.mem_toList.mp hW'))
    (by rw [Multiset.coe_toList]; exact h2) (by rw [Multiset.coe_toList]; exact hex)
    (by rw [Multiset.length_toList]; exact hn)
  rw [Multiset.length_toList] at h
  refine ⟨fun hle => h.1 (fun W hW' => hle W (Multiset.mem_toList.mp hW')), ?_⟩
  rintro ⟨W, hWS, hWr⟩
  exact h.2 ⟨W, Multiset.mem_toList.mpr hWS, hWr⟩

/-! ### Fields of every degree and the partition construction (Lemma 3) -/

theorem exists_field_ext (F : Type*) [Field F] [Finite F] (d : ℕ) (hd : 1 ≤ d) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Finite E), finrank F E = d := by
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : NeZero d := ⟨by omega⟩
  exact ⟨FiniteField.Extension F p d, inferInstance, inferInstance, inferInstance,
    FiniteField.finrank_extension F p d⟩

theorem mem_map_inr {X E : Type*} [AddCommGroup X] [Module F X] [AddCommGroup E] [Module F E]
    (W : Submodule F E) (p : X × E) :
    p ∈ W.map (LinearMap.inr F X E) ↔ p.1 = 0 ∧ p.2 ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨rfl, hw⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩

theorem graph_step {E : Type*} [Field E] [Algebra F E] (X : Submodule F E) :
    ∃ G : E → Submodule F (X × E), (∀ a, finrank F (G a) = finrank F X) ∧
      ∀ a (x : X) (y : E), (x, y) ∈ G a ↔ y = a * x := by
  refine ⟨fun a => LinearMap.range
    (LinearMap.prod LinearMap.id ((LinearMap.mulLeft F a).comp X.subtype)), ?_, ?_⟩
  · intro a
    apply LinearMap.finrank_range_of_inj
    intro x x' h
    have := congrArg Prod.fst h
    simpa using this
  · intro a x y
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hz
      change z = x at h1
      change a * (z : E) = y at h2
      rw [← h2, h1]
    · rintro rfl
      exact ⟨x, rfl⟩

/-- Lemma 3: the complement of a `d0`-space in dimension `d0 + r j` is partitioned by
`r`-spaces. -/
theorem hole_partition [Finite F] (r d0 : ℕ) (hr : 1 ≤ r) (h0 : r ≤ d0) :
    ∀ (j : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      finrank F V = d0 + r * j →
      ∃ (T : Submodule F V) (P : Multiset (Submodule F V)), finrank F T = d0 ∧
        (∀ W ∈ P, finrank F W = r) ∧ (∀ v, v ∉ T → mult P v = 1) ∧
        (∀ v ∈ T, v ≠ 0 → mult P v = 0) := by
  intro j
  induction j with
  | zero =>
    intro V _ _ _ hV
    refine ⟨⊤, 0, by simpa using hV, by simp, fun v hv => absurd trivial hv,
      fun v _ _ => by simp [mult]⟩
  | succ j ih =>
    intro V _ _ _ hV
    classical
    obtain ⟨E, _, _, _, hE⟩ := exists_field_ext F (d0 + r * j) (by omega)
    obtain ⟨T, P, hT, hP, h1, h0'⟩ := ih E hE
    obtain ⟨X, hX⟩ := small_space F (V := E) (d := r) (by omega)
    obtain ⟨G, hGr, hG⟩ := graph_step X
    letI := Fintype.ofFinite E
    obtain ⟨e⟩ : Nonempty ((X × E) ≃ₗ[F] V) := ⟨LinearEquiv.ofFinrankEq _ _ (by
      rw [hV, Module.finrank_prod, hX, hE]; ring)⟩
    have hmG1 : ∀ (x : X) (y : E), x ≠ 0 →
        mult ((Finset.univ : Finset E).val.map G) (x, y) = 1 := by
      intro x y hx
      have hx' : (x : E) ≠ 0 := fun h => hx (Subtype.ext h)
      unfold mult
      rw [Multiset.map_map, Finset.sum_map_val, Finset.sum_eq_single (y * (x : E)⁻¹)]
      · simp only [Function.comp_apply]
        rw [if_pos]
        rw [hG]
        field_simp
      · intro b _ hb
        simp only [Function.comp_apply]
        rw [if_neg]
        rw [hG]
        intro h
        apply hb
        rw [h]
        field_simp
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hmG0 : ∀ (y : E), y ≠ 0 →
        mult ((Finset.univ : Finset E).val.map G) ((0 : X), y) = 0 := by
      intro y hy
      unfold mult
      rw [Multiset.map_map, Finset.sum_map_val]
      apply Finset.sum_eq_zero
      intro a _
      simp only [Function.comp_apply]
      rw [if_neg]
      rw [hG]
      simpa using hy
    have hmI : ∀ (x : X) (y : E), mult (P.map (Submodule.map (LinearMap.inr F X E))) (x, y)
        = if x = 0 then mult P y else 0 := by
      intro x y
      unfold mult
      rw [Multiset.map_map]
      by_cases hx : x = 0
      · rw [if_pos hx]
        congr 1
        apply Multiset.map_congr rfl
        intro W _
        simp [mem_map_inr, hx]
      · rw [if_neg hx]
        apply Multiset.sum_eq_zero
        intro t ht
        obtain ⟨W, _, rfl⟩ := Multiset.mem_map.mp ht
        simp [mem_map_inr, hx]
    refine ⟨(T.map (LinearMap.inr F X E)).map (e : (X × E) →ₗ[F] V),
      ((Finset.univ : Finset E).val.map G + P.map (Submodule.map (LinearMap.inr F X E))).map
        (Submodule.map (e : (X × E) →ₗ[F] V)), ?_, ?_, ?_, ?_⟩
    · rw [LinearEquiv.finrank_map_eq, ← hT]
      exact (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective _ LinearMap.inr_injective T)).symm
    · intro W hW
      obtain ⟨W1, hW1, rfl⟩ := Multiset.mem_map.mp hW
      rw [LinearEquiv.finrank_map_eq]
      rcases Multiset.mem_add.mp hW1 with h | h
      · obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp h
        rw [hGr, hX]
      · obtain ⟨W0, hW0, rfl⟩ := Multiset.mem_map.mp h
        rw [← hP W0 hW0]
        exact (LinearEquiv.finrank_eq
          (Submodule.equivMapOfInjective _ LinearMap.inr_injective W0)).symm
    · intro v hv
      rw [mult_map_equiv, mult_add]
      rcases hxy : e.symm v with ⟨x, y⟩
      have hv' : ¬ (x = 0 ∧ y ∈ T) := by
        intro h
        apply hv
        rw [Submodule.mem_map_equiv, hxy, mem_map_inr]
        exact h
      rw [hmI]
      by_cases hx : x = 0
      · subst hx
        have hyT : y ∉ T := fun h => hv' ⟨rfl, h⟩
        have hy0 : y ≠ 0 := fun h => hyT (h ▸ T.zero_mem)
        rw [hmG0 y hy0, if_pos rfl, h1 y hyT]
      · rw [hmG1 x y hx, if_neg hx]
    · intro v hv hv0
      rw [mult_map_equiv, mult_add]
      rcases hxy : e.symm v with ⟨x, y⟩
      rw [Submodule.mem_map_equiv, hxy, mem_map_inr] at hv
      obtain ⟨hx, hy⟩ := hv
      simp only at hx hy
      subst hx
      have hy0 : y ≠ 0 := by
        intro h
        apply hv0
        have h3 : e.symm v = 0 := by rw [hxy, h]; rfl
        simpa using h3
      rw [hmI, hmG0 y hy0, if_pos rfl, h0' y hy hy0]

end Lists

open Module

section Binary

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem two_elems [Finite F] (hq : Nat.card F = 2) :
    (∀ a : F, a = 0 ∨ a = 1) ∧ (1 + 1 : F) = 0 := by
  classical
  letI := Fintype.ofFinite F
  have hc : Fintype.card F = 2 := by rw [← Nat.card_eq_fintype_card]; exact hq
  have hu : ({0, 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair zero_ne_one, hc])
  have h01 : ∀ a : F, a = 0 ∨ a = 1 := by
    intro a
    have := Finset.mem_univ a
    rw [← hu] at this
    simpa using this
  refine ⟨h01, ?_⟩
  rcases h01 (1 + 1) with h | h
  · exact h
  · exact absurd (add_right_cancel (h.trans (zero_add 1).symm)) one_ne_zero

open Classical in
/-- Over the field with two elements, a functional that is nonzero somewhere on a
translation-closed finite set is nonzero on exactly half of it. -/
theorem count_core [Finite F] (hq : Nat.card F = 2) {U : Type*} [AddCommGroup U] [Module F U]
    (s : Finset U) (φ : U →ₗ[F] F) (u0 : U) (h0 : φ u0 ≠ 0) (hs : ∀ u ∈ s, u + u0 ∈ s) :
    2 * (s.filter fun u => φ u ≠ 0).card = s.card := by
  obtain ⟨h01, h11⟩ := two_elems hq
  have hu : u0 + u0 = 0 := by
    rw [← two_smul F u0, ← one_add_one_eq_two, h11, zero_smul]
  have hφ0 : φ u0 = 1 := (h01 _).resolve_left h0
  have key : (s.filter fun u => φ u ≠ 0).card = (s.filter fun u => ¬ φ u ≠ 0).card := by
    apply Finset.card_bij' (fun u _ => u + u0) (fun u _ => u + u0)
    · intro u hu'
      rw [Finset.mem_filter] at hu' ⊢
      refine ⟨hs u hu'.1, ?_⟩
      rw [map_add, hφ0, (h01 (φ u)).resolve_left hu'.2, h11]
      exact fun h => h rfl
    · intro u hu'
      rw [Finset.mem_filter] at hu' ⊢
      refine ⟨hs u hu'.1, ?_⟩
      have h3 : φ u = 0 := not_not.mp hu'.2
      rw [map_add, hφ0, h3, zero_add]
      exact one_ne_zero
    · intro u _
      rw [add_assoc, hu, add_zero]
    · intro u _
      rw [add_assoc, hu, add_zero]
  have hsplit : (s.filter fun u => φ u ≠ 0).card + (s.filter fun u => ¬ φ u ≠ 0).card
      = s.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : φ u ≠ 0 <;> simp [h]
  omega

open Classical in
theorem card_filter_mem {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (W : Submodule F V) : (Finset.univ.filter fun v : V => v ∈ W).card = Nat.card W := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

open Classical in
/-- Lemma 5: the binary obstruction. -/
theorem lemma5 [Finite F] (hq : Nat.card F = 2) {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] (r : ℕ) (hr : 3 ≤ r) (w : V → ℕ) (hw0 : w 0 = 0)
    (hsum : ∑ v, w v = 2 ^ r + 1)
    (hdiv : ∀ g : V →ₗ[F] F, 2 ^ (r - 1) ∣ ∑ v, if g v ≠ 0 then w v else 0) : False := by
  obtain ⟨h01, h11⟩ := two_elems hq
  have h2F : (2 : F) = 0 := by rw [← one_add_one_eq_two]; exact h11
  haveI : Finite (V →ₗ[F] F) :=
    Finite.of_injective (fun g => (g : V → F)) DFunLike.coe_injective
  letI := Fintype.ofFinite (V →ₗ[F] F)
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (r - 1) := ⟨_, rfl⟩
  have hP4 : 4 ≤ P := by
    have h3 : 2 ^ 2 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hP]
    omega
  have h2P : 2 ^ r = 2 * P := by
    rw [hP, ← pow_succ']
    congr 1
    omega
  rw [← hP] at hdiv
  obtain ⟨S, hS⟩ : ∃ S : (V →ₗ[F] F) → ℕ, ∀ g, S g = ∑ v, if g v ≠ 0 then w v else 0 :=
    ⟨_, fun _ => rfl⟩
  have hSle : ∀ g, S g ≤ 2 * P + 1 := by
    intro g
    rw [hS, ← h2P, ← hsum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs <;> omega
  have hS0 : S 0 = 0 := by
    rw [hS]
    simp
  have hSdiv : ∀ g, P ∣ S g := fun g => by rw [hS]; exact hdiv g
  have hexg : ∀ v : V, v ≠ 0 → ∃ g0 : V →ₗ[F] F, g0 v ≠ 0 := by
    intro v hv
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff F v).mp hcon)
  obtain ⟨Nv, hNv⟩ : ∃ Nv : V → ℕ, ∀ v,
      Nv v = (Finset.univ.filter fun g : V →ₗ[F] F => g v ≠ 0).card := ⟨_, fun _ => rfl⟩
  have hN : ∀ v : V, v ≠ 0 → 2 * Nv v = Fintype.card (V →ₗ[F] F) := by
    intro v hv
    obtain ⟨g0, hg0⟩ := hexg v hv
    have h3 := count_core hq (Finset.univ : Finset (V →ₗ[F] F)) (LinearMap.applyₗ v) g0
      (by simpa using hg0) (fun _ _ => Finset.mem_univ _)
    rw [hNv, ← Finset.card_univ, ← h3]
    simp
  have htot : ∑ g, S g = ∑ v, w v * Nv v := by
    simp only [hS]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [hNv, Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> simp
  obtain ⟨v1, -, hv1⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ v, w v ≠ 0 by rw [hsum]; omega)
  have hv10 : v1 ≠ 0 := fun h => hv1 (by rw [h, hw0])
  obtain ⟨N, hNdef⟩ : ∃ N, N = Nv v1 := ⟨_, rfl⟩
  have hc : 2 * N = Fintype.card (V →ₗ[F] F) := by rw [hNdef]; exact hN v1 hv10
  have hNpos : 1 ≤ N := by
    have : 0 < Fintype.card (V →ₗ[F] F) := Fintype.card_pos
    omega
  have htot2 : ∑ g, S g = (2 * P + 1) * N := by
    rw [htot, ← h2P, ← hsum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v = 0
    · rw [hv, hw0]
      simp
    · have h3 := hN v hv
      have h4 : Nv v = N := by omega
      rw [h4]
  have hmod : ∀ g, S g = 0 ∨ S g = P ∨ S g = 2 * P := by
    intro g
    obtain ⟨t, ht⟩ := hSdiv g
    have h3 := hSle g
    have ht2 : t ≤ 2 := by
      by_contra h
      have h4 : P * 3 ≤ P * t := Nat.mul_le_mul_left P (by omega)
      omega
    have h5 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases h5 with h | h | h
    · left; rw [ht, h, mul_zero]
    · right; left; rw [ht, h, mul_one]
    · right; right; rw [ht, h, mul_comm]
  obtain ⟨f, hf⟩ : ∃ f, S f = 2 * P := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ g ∈ (Finset.univ.erase (0 : V →ₗ[F] F)), S g ≤ P := by
      intro g _
      rcases hmod g with h | h | h
      · omega
      · omega
      · exact absurd h (hcon g)
    have h1 := Finset.sum_le_card_nsmul _ _ _ hle
    rw [Finset.sum_erase _ hS0, htot2, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← hc, smul_eq_mul] at h1
    have e1 : (2 * P + 1) * N = 2 * (N * P) + N := by ring
    have e2 : (2 * N - 1) * P = 2 * (N * P) - P := by
      rw [Nat.sub_mul, one_mul, mul_assoc]
    rw [e1, e2] at h1
    omega
  have hZ : ∑ v, (if f v ≠ 0 then 0 else w v) = 1 := by
    have h3 : S f + ∑ v, (if f v ≠ 0 then 0 else w v) = 2 ^ r + 1 := by
      rw [← hsum, hS, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    omega
  obtain ⟨v0, -, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ v, (if f v ≠ 0 then 0 else w v) ≠ 0 by rw [hZ]; exact one_ne_zero)
  have hfv0 : f v0 = 0 := by
    by_contra h
    exact hv0 (if_pos h)
  have hrest := Finset.add_sum_erase Finset.univ (fun v => if f v ≠ 0 then 0 else w v)
    (Finset.mem_univ v0)
  rw [hZ] at hrest
  have hwv0' : (if f v0 ≠ 0 then 0 else w v0) = w v0 := if_neg (not_not.mpr hfv0)
  simp only [hwv0'] at hrest
  rw [hwv0'] at hv0
  have hwv0 : w v0 = 1 := by omega
  have hothers : ∀ v, v ≠ v0 → f v = 0 → w v = 0 := by
    intro v hv hfv
    have hz : ∑ x ∈ Finset.univ.erase v0, (if f x ≠ 0 then 0 else w x) = 0 := by omega
    have h3 := (Finset.sum_eq_zero_iff.mp hz) v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩)
    rwa [if_neg (not_not.mpr hfv)] at h3
  have hv00 : v0 ≠ 0 := fun h => by
    rw [h, hw0] at hwv0
    omega
  obtain ⟨g, hg⟩ := hexg v0 hv00
  have hgv0 : g v0 = 1 := (h01 _).resolve_left hg
  have hid : S g + S (f + g) = S f + 2 := by
    have h2 : (2 : ℕ) = ∑ v : V, if v = v0 then 2 else 0 := by simp
    rw [hS, hS, hS]
    conv_rhs => rw [h2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [LinearMap.add_apply]
    by_cases hv : v = v0
    · rw [hv, hfv0, hgv0]
      simp [hwv0]
    · rcases h01 (f v) with hf0 | hf1
      · have h3 := hothers v hv hf0
        simp [h3, hv]
      · rcases h01 (g v) with hg0 | hg1
        · simp [hf1, hg0, hv]
        · simp [hf1, hg1, h11, h2F, hv]
  have h3 : P ∣ S g + S (f + g) := Dvd.dvd.add (hSdiv g) (hSdiv (f + g))
  rw [hid, hf] at h3
  have h4 : P ∣ 2 := (Nat.dvd_add_right (dvd_mul_left P 2)).mp h3
  have h5 := Nat.le_of_dvd (by norm_num) h4
  omega

open Classical in
/-- Lemma 6, upper bound: over the binary field with `2(2^k-1) = B(2^r-1) + 2`, every AMDS
code of dimension `k = m + r` has length at most `B - 2`. -/
theorem amds_bound_binary [Finite F] [Finite K] {m r n : ℕ} (hq : Nat.card F = 2)
    (hm : finrank F K = m) (hr3 : 3 ≤ r) (hlt : r < m) (B : ℕ)
    (hB : 2 * (2 ^ (m + r) - 1) = B * (2 ^ r - 1) + 2)
    (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r) (ha : IsAMDS F K C) :
    n + 2 ≤ B := by
  by_contra hcon
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite C
  have hk4 : 2 ^ 2 ≤ 2 ^ (m + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr1 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := by
    refine ⟨B - 1, ?_⟩
    have : B ≠ 0 := by
      intro h
      rw [h] at hB
      omega
    omega
  rw [add_one_mul] at hB
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := b) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hker (i : Fin n) : ∃ W : Submodule F C, finrank F W = r ∧ ∀ x ∈ W, x.val i = 0 := by
    let φ : C →ₗ[F] K := (LinearMap.proj i).comp C.subtype
    have hd := φ.finrank_range_add_finrank_ker
    have he := (LinearMap.range φ).finrank_le
    obtain ⟨A, hA⟩ := small_space F (V := LinearMap.ker φ) (d := r) (by omega)
    refine ⟨A.map (LinearMap.ker φ).subtype, by rw [Submodule.finrank_map_subtype_eq, hA], ?_⟩
    rintro x ⟨y, -, rfl⟩
    exact y.property
  choose W hWr hWz using hker
  obtain ⟨cnt, hcntdef⟩ : ∃ cnt : C → ℕ, ∀ v, cnt v = ∑ i ∈ J, if v ∈ W i then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hcnt : ∀ v : C, v ≠ 0 → cnt v ≤ 2 := by
    intro v hv
    have h := ((amds_iff_zeros F K C hm hc (by omega) hlt).mp ha).1 v.val v.property
      (fun e => hv (Subtype.ext e))
    rw [Set.ncard_eq_toFinset_card'] at h
    have h' : (∑ i : Fin n, if v.val i = 0 then 1 else (0 : ℕ)) ≤ 2 := by
      simpa [← Finset.sum_filter] using h
    refine le_trans ?_ h'
    rw [hcntdef]
    refine le_trans (Finset.sum_le_sum (g := fun i => if v.val i = 0 then 1 else (0 : ℕ))
      (fun i _ => ?_)) (Finset.sum_le_sum_of_subset (Finset.subset_univ J))
    by_cases hvi : v ∈ W i
    · simp [hvi, hWz i v hvi]
    · simp [hvi]
  obtain ⟨w, hwdef⟩ : ∃ w : C → ℕ, ∀ v, w v = if v = 0 then 0 else 2 - cnt v :=
    ⟨_, fun _ => rfl⟩
  have hcardC : Fintype.card C = 2 ^ (m + r) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := C), hc, ← Nat.card_eq_fintype_card, hq]
  have hcardW : ∀ i, Nat.card (W i) = 2 ^ r := fun i => by
    rw [Module.natCard_eq_pow_finrank (K := F), hq, hWr]
  have hWcount : ∀ i, (Finset.univ.filter fun v : C => v ≠ 0 ∧ v ∈ W i).card = 2 ^ r - 1 := by
    intro i
    have h3 : (Finset.univ.filter fun v : C => v ≠ 0 ∧ v ∈ W i)
        = (Finset.univ.filter fun v : C => v ∈ W i).erase 0 := by
      ext v
      simp
    rw [h3, Finset.card_erase_of_mem (by simp), card_filter_mem, hcardW]
  have hsum : ∑ v, w v = 2 ^ r + 1 := by
    have e1 : ∑ v : C, (w v + if v = 0 then 0 else cnt v) = 2 * (2 ^ (m + r) - 1) := by
      have h3 : ∀ v : C, (w v + if v = 0 then 0 else cnt v) = if v = 0 then 0 else 2 := by
        intro v
        by_cases hv : v = 0
        · simp [hwdef, hv]
        · have := hcnt v hv
          simp only [hwdef, if_neg hv]
          omega
      rw [Finset.sum_congr rfl (fun v _ => h3 v),
        ← Finset.sum_erase Finset.univ (a := (0 : C)) (by simp),
        Finset.sum_congr rfl (fun v hv => if_neg (Finset.ne_of_mem_erase hv)),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        hcardC, smul_eq_mul, mul_comm]
    have e2 : ∑ v : C, (if v = 0 then 0 else cnt v) = b * (2 ^ r - 1) := by
      have h3 : ∀ v : C, (if v = 0 then 0 else cnt v)
          = ∑ i ∈ J, if (v ≠ 0 ∧ v ∈ W i) then 1 else 0 := by
        intro v
        by_cases hv : v = 0
        · simp [hv]
        · simp [hv, hcntdef]
      rw [Finset.sum_congr rfl (fun v _ => h3 v), Finset.sum_comm,
        Finset.sum_congr rfl (fun i _ => (Finset.card_filter _ _).symm.trans (hWcount i)),
        Finset.sum_const, hJ, smul_eq_mul]
    rw [Finset.sum_add_distrib, e2] at e1
    omega
  have hdiv : ∀ g : C →ₗ[F] F, 2 ^ (r - 1) ∣ ∑ v, if g v ≠ 0 then w v else 0 := by
    intro g
    have e1 : (∑ v : C, if g v ≠ 0 then w v else 0) + ∑ v : C, (if g v ≠ 0 then cnt v else 0)
        = 2 * (Finset.univ.filter fun v : C => g v ≠ 0).card := by
      rw [← Finset.sum_add_distrib, Finset.card_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hg : g v ≠ 0
      · have hv : v ≠ 0 := fun h => hg (by rw [h, map_zero])
        have := hcnt v hv
        simp only [if_pos hg, hwdef, if_neg hv]
        omega
      · simp [hg]
    have e2 : 2 ^ (r - 1) ∣ 2 * (Finset.univ.filter fun v : C => g v ≠ 0).card := by
      by_cases hex : ∃ v0, g v0 ≠ 0
      · obtain ⟨v0, hv0⟩ := hex
        have h3 := count_core hq Finset.univ g v0 hv0 (fun _ _ => Finset.mem_univ _)
        rw [h3, Finset.card_univ, hcardC]
        exact pow_dvd_pow 2 (by omega)
      · push Not at hex
        have h3 : (Finset.univ.filter fun v : C => g v ≠ 0) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro v _
          exact not_not.mpr (hex v)
        rw [h3]
        simp
    have e3 : 2 ^ (r - 1) ∣ ∑ v : C, (if g v ≠ 0 then cnt v else 0) := by
      have h3 : ∀ v : C, (if g v ≠ 0 then cnt v else 0)
          = ∑ i ∈ J, if (v ∈ W i ∧ g v ≠ 0) then 1 else 0 := by
        intro v
        by_cases hg : g v ≠ 0
        · simp [hg, hcntdef]
        · simp [hg]
      rw [Finset.sum_congr rfl (fun v _ => h3 v), Finset.sum_comm]
      apply Finset.dvd_sum
      intro i _
      rw [← Finset.card_filter]
      by_cases hex : ∃ v0 ∈ W i, g v0 ≠ 0
      · obtain ⟨v0, hv0W, hv0⟩ := hex
        have h1 := count_core hq (Finset.univ.filter fun v : C => v ∈ W i) g v0 hv0
          (fun u hu => by
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, (W i).add_mem hu.2 hv0W⟩)
        rw [Finset.filter_filter, card_filter_mem, hcardW] at h1
        have h4 : 2 ^ r = 2 * 2 ^ (r - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have h5 : (Finset.univ.filter fun v : C => v ∈ W i ∧ g v ≠ 0).card = 2 ^ (r - 1) := by
          omega
        rw [h5]
      · push Not at hex
        have h4 : (Finset.univ.filter fun v : C => v ∈ W i ∧ g v ≠ 0) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro v _ hv
          exact hv.2 (hex v hv.1)
        rw [h4]
        simp
    rw [← e1] at e2
    exact (Nat.dvd_add_left e3).mp e2
  exact lemma5 hq r hr3 w (by rw [hwdef]; simp) hsum hdiv

end Binary

open Module

section Assemble

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

open Classical in
/-- Double counting: total multiplicity of the nonzero vectors equals the total number of
nonzero vectors of the listed subspaces. -/
theorem sum_mult [Finite F] {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype V] (S : Multiset (Submodule F V)) :
    ∑ v : V, (if v = 0 then 0 else mult S v)
      = (S.map fun W : Submodule F V => Nat.card F ^ finrank F W - 1).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [mult]
  | cons W S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have h3 : ∀ v : V, (if v = 0 then 0 else mult (W ::ₘ S) v)
        = (if (v ≠ 0 ∧ v ∈ W) then 1 else 0) + (if v = 0 then 0 else mult S v) := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · simp [mult, hv]
    rw [Finset.sum_congr rfl (fun v _ => h3 v), Finset.sum_add_distrib, ← Finset.card_filter]
    congr 1
    have h4 : (Finset.univ.filter fun v : V => v ≠ 0 ∧ v ∈ W)
        = (Finset.univ.filter fun v : V => v ∈ W).erase 0 := by
      ext v
      simp
    rw [h4, Finset.card_erase_of_mem (by simp), card_filter_mem,
      Module.natCard_eq_pow_finrank (K := F)]

theorem sum_uniform {V : Type*} [AddCommGroup V] [Module F V] (S : Multiset (Submodule F V))
    (r c : ℕ) (h : ∀ W ∈ S, finrank F W = r) :
    (S.map fun W : Submodule F V => c ^ finrank F W - 1).sum = Multiset.card S * (c ^ r - 1) := by
  rw [Multiset.map_congr rfl (fun W hW => by rw [h W hW]), Multiset.map_const',
    Multiset.sum_replicate, smul_eq_mul]

open Classical in
/-- Counting the blocks of a partition of the complement of `T`. -/
theorem partition_card [Finite F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {r : ℕ} (T : Submodule F V) (P : Multiset (Submodule F V))
    (hP : ∀ W ∈ P, finrank F W = r) (h1 : ∀ v, v ∉ T → mult P v = 1)
    (h0 : ∀ v ∈ T, v ≠ 0 → mult P v = 0) :
    Multiset.card P * (Nat.card F ^ r - 1) + Nat.card F ^ finrank F T
      = Nat.card F ^ finrank F V := by
  haveI : Finite V := Module.finite_of_finite F
  letI := Fintype.ofFinite V
  have h := sum_mult P
  rw [sum_uniform P r _ hP] at h
  have h3 : ∀ v : V, (if v = 0 then 0 else mult P v) = if v ∈ T then 0 else 1 := by
    intro v
    by_cases hv : v ∈ T
    · by_cases hv0 : v = 0
      · rw [if_pos hv0, if_pos hv]
      · rw [if_neg hv0, if_pos hv, h0 v hv hv0]
    · have hv0 : v ≠ 0 := fun h => hv (h ▸ T.zero_mem)
      rw [if_neg hv0, if_neg hv, h1 v hv]
  rw [Finset.sum_congr rfl (fun v _ => h3 v)] at h
  have h4 : (∑ v : V, if v ∈ T then 0 else 1) + (Finset.univ.filter fun v : V => v ∈ T).card
      = Fintype.card V := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.card_univ,
      Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ T <;> simp [hv]
  rw [card_filter_mem, Module.natCard_eq_pow_finrank (K := F) (V := T),
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := V), h] at h4
  exact h4

open Classical in
/-- Counting for a list in which every nonzero vector has multiplicity exactly two. -/
theorem double_sum [Finite F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Multiset (Submodule F V))
    (h2 : ∀ v : V, v ≠ 0 → mult S v = 2) :
    (S.map fun W : Submodule F V => Nat.card F ^ finrank F W - 1).sum + 2 = 2 * Nat.card F ^ finrank F V := by
  haveI : Finite V := Module.finite_of_finite F
  letI := Fintype.ofFinite V
  have h := sum_mult S
  have h3 : ∀ v : V, (if v = 0 then 0 else mult S v) = if v = 0 then 0 else 2 := by
    intro v
    by_cases hv : v = 0
    · rw [if_pos hv, if_pos hv]
    · rw [if_neg hv, if_neg hv, h2 v hv]
  rw [Finset.sum_congr rfl (fun v _ => h3 v),
    ← Finset.sum_erase Finset.univ (a := (0 : V)) (by simp),
    Finset.sum_congr rfl (fun v hv => if_neg (Finset.ne_of_mem_erase hv)),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := V),
    smul_eq_mul] at h
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 1 ≤ Nat.card F ^ finrank F V := Nat.one_le_pow _ _ (by omega)
  omega

theorem exists_not_mem {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Submodule F V) (h : finrank F T < finrank F V) : ∃ v : V, v ∉ T := by
  by_contra hcon
  push Not at hcon
  have h3 : T = ⊤ := Submodule.eq_top_iff'.mpr hcon
  rw [h3, finrank_top] at h
  omega

theorem U_lt_B (q k r B : ℕ) (hB : B * (q ^ r - 1) + 2 = 2 * q ^ k) (hq : 2 ≤ q)
    (hk : 1 ≤ k) : boundU q k r < B := by
  unfold boundU
  have h1 : 0 < (q - 1) * q ^ r := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have h2 : 2 ^ 1 ≤ q ^ k := le_trans (Nat.pow_le_pow_left hq 1) (Nat.pow_le_pow_right (by omega) hk)
  apply Nat.div_lt_of_lt_mul
  rw [mul_comm (q ^ r - 1) B]
  omega

theorem arithA (q N c : ℕ) (hq : 2 ≤ q) (h : c * (q - 1) + (q ^ 2 - 1) = 2 * N) :
    (2 * N - (q - 1) * q ^ 1) / (q ^ 1 - 1) = c + 1 ∧ 2 * N / (q ^ 1 - 1) = c + 1 + q := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
  have e0 : t + 2 - 1 = t + 1 := rfl
  have e1 : (t + 2) ^ 2 - 1 = (t + 3) * (t + 1) := by
    have : (t + 2) ^ 2 = (t + 3) * (t + 1) + 1 := by ring
    omega
  rw [e0, e1] at h
  rw [pow_one, e0]
  constructor
  · have h3 : 2 * N = (c + 1) * (t + 1) + (t + 1) * (t + 2) := by rw [← h]; ring
    rw [h3, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  · have h3 : 2 * N = (c + 1 + (t + 2)) * (t + 1) := by rw [← h]; ring
    rw [h3, Nat.mul_div_cancel _ (by omega)]

/-- Claim 1, NMDS part: for `r ∣ m` the doubled spread attains `B`, and `B` is exact. -/
theorem claim1_nmds [Finite F] [Finite K] {m r : ℕ} (hm : finrank F K = m) (hr : 1 ≤ r)
    (hlt : r < m) (hdvd : r ∣ m) :
    boundB (Nat.card F) (m + r) r ∈ nmdsLengths F K (m + r) ∧
    boundB (Nat.card F) (m + r) r * (Nat.card F ^ r - 1) + 2 = 2 * Nat.card F ^ (m + r) := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨V, _, _, _, hV⟩ := exists_field_ext F (m + r) (by omega)
  obtain ⟨T, P, hT, hP, h1, h0⟩ := hole_partition (F := F) r r hr le_rfl (m / r) V
    (by rw [hV, Nat.mul_div_cancel' hdvd]; ring)
  obtain ⟨S, hS⟩ : ∃ S : Multiset (Submodule F V), S = P + P + {T} + {T} := ⟨_, rfl⟩
  have hSr : ∀ W ∈ S, finrank F W = r := by
    intro W hW
    simp only [hS, Multiset.mem_add, Multiset.mem_singleton] at hW
    rcases hW with ((h | h) | h) | h
    · exact hP W h
    · exact hP W h
    · rw [h, hT]
    · rw [h, hT]
  have hm2 : ∀ v : V, v ≠ 0 → mult S v = 2 := by
    intro v hv
    rw [hS, mult_add, mult_add, mult_add, mult_singleton]
    by_cases hvT : v ∈ T
    · simp [h0 v hvT hv, hvT]
    · simp [h1 v hvT, hvT]
  have hcount := double_sum S hm2
  rw [sum_uniform S r _ hSr, hV] at hcount
  have hpc := partition_card T P hP h1 h0
  rw [hT, hV] at hpc
  have hpow : Nat.card F ^ r < Nat.card F ^ (m + r) := Nat.pow_lt_pow_right hq (by omega)
  have hr1 : 1 < Nat.card F ^ r := Nat.one_lt_pow (by omega) hq
  have hP1 : 1 ≤ Multiset.card P := by
    by_contra h
    have h3 : Multiset.card P = 0 := by omega
    rw [h3, zero_mul, zero_add] at hpc
    omega
  have hcard : Multiset.card S = 2 * Multiset.card P + 2 := by
    rw [hS, Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_singleton]
    omega
  have hB : boundB (Nat.card F) (m + r) r = Multiset.card S := by
    unfold boundB
    apply Nat.div_eq_of_eq_mul_left (by omega)
    omega
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hV]; omega)
  have hl := lengths_of_multiset (K := K) hm hr hlt hV S (fun W hW => (hSr W hW).ge)
    (fun v hv => (hm2 v hv).le) ⟨v, hv, hm2 v hv⟩ (by omega)
  rw [hB]
  exact ⟨hl.1 (fun W hW => by rw [hSr W hW]; omega), hcount⟩

/-- Claim 1, `r = 1`: the dually AMDS maximum `U = B - q` is attained. -/
theorem claim1_da [Finite F] [Finite K] {m : ℕ} (hm : finrank F K = m) (hlt : 1 < m) :
    boundU (Nat.card F) (m + 1) 1 ∈ daLengths F K (m + 1) ∧
    boundU (Nat.card F) (m + 1) 1 = boundB (Nat.card F) (m + 1) 1 - Nat.card F := by
  classical
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨V, _, _, _, hV⟩ := exists_field_ext F (m + 1) (by omega)
  obtain ⟨T1, P1, hT1, hP1, h11, h10⟩ := hole_partition (F := F) 1 1 le_rfl le_rfl m V
    (by rw [hV]; ring)
  obtain ⟨T, P, hT, hP, h1, h0⟩ := hole_partition (F := F) 1 2 le_rfl (by norm_num) (m - 1) V
    (by rw [hV]; omega)
  obtain ⟨S0, hS0⟩ : ∃ S0 : Multiset (Submodule F V), S0 = P1 + {T1} + P := ⟨_, rfl⟩
  have hS0r : ∀ W ∈ S0, finrank F W = 1 := by
    intro W hW
    simp only [hS0, Multiset.mem_add, Multiset.mem_singleton] at hW
    rcases hW with (h | h) | h
    · exact hP1 W h
    · rw [h, hT1]
    · exact hP W h
  have hm2 : ∀ v : V, v ≠ 0 → mult (S0 + {T}) v = 2 := by
    intro v hv
    rw [hS0, mult_add, mult_add, mult_add, mult_singleton, mult_singleton]
    by_cases hv1 : v ∈ T1 <;> by_cases hvT : v ∈ T
    · simp [h10 v hv1 hv, h0 v hvT hv, hv1, hvT]
    · simp [h10 v hv1 hv, h1 v hvT, hv1, hvT]
    · simp [h11 v hv1, h0 v hvT hv, hv1, hvT]
    · simp [h11 v hv1, h1 v hvT, hv1, hvT]
  have hcount := double_sum (S0 + {T}) hm2
  rw [Multiset.map_add, Multiset.sum_add, sum_uniform S0 1 _ hS0r, Multiset.map_singleton,
    Multiset.sum_singleton, hT, hV] at hcount
  have hpc := partition_card T1 P1 hP1 h11 h10
  rw [hT1, hV] at hpc
  have hpow : Nat.card F ^ 1 < Nat.card F ^ (m + 1) := Nat.pow_lt_pow_right hq (by omega)
  have hP1pos : 1 ≤ Multiset.card P1 := by
    by_contra h
    have h3 : Multiset.card P1 = 0 := by omega
    rw [h3, zero_mul, zero_add] at hpc
    omega
  have hc2 : Multiset.card S0 = Multiset.card P1 + 1 + Multiset.card P := by
    rw [hS0, Multiset.card_add, Multiset.card_add, Multiset.card_singleton]
  have hpos : 1 ≤ Nat.card F ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
  have hN : Multiset.card S0 * (Nat.card F - 1) + (Nat.card F ^ 2 - 1)
      = 2 * (Nat.card F ^ (m + 1) - 1) := by
    rw [pow_one] at hcount
    omega
  obtain ⟨hU, hBv⟩ := arithA (Nat.card F) (Nat.card F ^ (m + 1) - 1) (Multiset.card S0) hq hN
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hV]; omega)
  have hdim : ∀ W ∈ S0 + {T}, 1 ≤ finrank F W := by
    intro W hW
    rcases Multiset.mem_add.mp hW with h | h
    · rw [hS0r W h]
    · rw [Multiset.mem_singleton.mp h, hT]
      omega
  have hl := lengths_of_multiset (K := K) hm le_rfl hlt hV (S0 + {T}) hdim
    (fun v hv => (hm2 v hv).le) ⟨v, hv, hm2 v hv⟩
    (by rw [Multiset.card_add, Multiset.card_singleton]; omega)
  have hUeq : boundU (Nat.card F) (m + 1) 1 = Multiset.card (S0 + {T}) := by
    unfold boundU
    rw [hU, Multiset.card_add, Multiset.card_singleton]
  refine ⟨?_, ?_⟩
  · rw [hUeq]
    exact hl.2 ⟨T, Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self T)), by rw [hT]⟩
  · unfold boundU boundB
    rw [hU, hBv]
    omega

/-- Claim 2: binary projection (Lemma 4). -/
theorem claim2 [Finite F] [Finite K] {m r : ℕ} (hq : Nat.card F = 2) (hm : finrank F K = m)
    (hr : 1 < r) (hlt : r < m) (hdvd : r ∣ m + 1) :
    boundB (Nat.card F) (m + r) r ∈ nmdsLengths F K (m + r) ∧
    boundB (Nat.card F) (m + r) r = boundU (Nat.card F) (m + r) r + 1 := by
  classical
  obtain ⟨h01, h11⟩ := two_elems hq
  obtain ⟨M, _, _, _, hM⟩ := exists_field_ext F (m + r + 1) (by omega)
  obtain ⟨T, P, hT, hP, h1, h0⟩ := hole_partition (F := F) r r (by omega) le_rfl ((m + 1) / r) M
    (by rw [hM, Nat.mul_div_cancel' hdvd]; ring)
  obtain ⟨ℓ, hℓT, hℓ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show T ≠ ⊥ by intro h; rw [h, finrank_bot] at hT; omega)
  have hℓW : ∀ W ∈ P, ℓ ∉ W := mult_eq_zero P ℓ (h0 ℓ hℓT hℓ0)
  have hLmem : ∀ x : M, x ∈ (F ∙ ℓ) → x = 0 ∨ x = ℓ := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rcases h01 a with h | h
    · left; rw [h, zero_smul]
    · right; rw [h, one_smul]
  have hV : finrank F (M ⧸ (F ∙ ℓ)) = m + r := by
    have h3 := (F ∙ ℓ).finrank_quotient_add_finrank
    rw [finrank_span_singleton hℓ0, hM] at h3
    omega
  obtain ⟨π, hπ⟩ : ∃ π : M →ₗ[F] M ⧸ (F ∙ ℓ), π = (F ∙ ℓ).mkQ := ⟨_, rfl⟩
  have hπs : Function.Surjective π := by rw [hπ]; exact Submodule.mkQ_surjective _
  have hπ0 : ∀ x : M, π x = 0 → x = 0 ∨ x = ℓ := by
    intro x hx
    rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact hLmem x hx
  have hπℓ : π ℓ = 0 := by
    rw [hπ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self ℓ
  have hπeq : ∀ x y : M, π x = π y → x = y ∨ x = y + ℓ := by
    intro x y h
    have h3 : π (x - y) = 0 := by rw [map_sub, h, sub_self]
    rcases hπ0 _ h3 with h4 | h4
    · left; exact sub_eq_zero.mp h4
    · right; rw [← h4]; abel
  have hind : ∀ W ∈ P, ∀ v : M, (if π v ∈ W.map π then 1 else 0)
      = (if v ∈ W then 1 else 0) + (if v + ℓ ∈ W then 1 else (0 : ℕ)) := by
    intro W hW v
    by_cases hv : v ∈ W
    · have hvl : v + ℓ ∉ W := fun h => hℓW W hW (by
        have h3 := W.sub_mem h hv
        simpa using h3)
      rw [if_pos hv, if_neg hvl, if_pos ⟨v, hv, rfl⟩]
    · by_cases hvl : v + ℓ ∈ W
      · rw [if_neg hv, if_pos hvl, if_pos ⟨v + ℓ, hvl, by rw [map_add, hπℓ, add_zero]⟩]
      · rw [if_neg hv, if_neg hvl, if_neg]
        rintro ⟨w, hw, hwv⟩
        rcases hπeq w v hwv with h | h
        · exact hv (h ▸ hw)
        · exact hvl (h ▸ hw)
  have hmultπ : ∀ v : M, mult (P.map (Submodule.map π)) (π v) = mult P v + mult P (v + ℓ) := by
    intro v
    unfold mult
    rw [Multiset.map_map, ← Multiset.sum_map_add]
    congr 1
    apply Multiset.map_congr rfl
    intro W hW
    exact hind W hW v
  have hle1 : ∀ x : M, x ≠ 0 → mult P x ≤ 1 := by
    intro x hx
    by_cases hxT : x ∈ T
    · rw [h0 x hxT hx]
      omega
    · rw [h1 x hxT]
  have hSr : ∀ W ∈ P.map (Submodule.map π), finrank F W = r := by
    intro W hW
    obtain ⟨W0, hW0, rfl⟩ := Multiset.mem_map.mp hW
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, hP W0 hW0]
    intro x y hxy
    have h3 : π x.val = π y.val := hxy
    rcases hπeq _ _ h3 with h | h
    · exact Subtype.ext h
    · exfalso
      apply hℓW W0 hW0
      have h4 := W0.sub_mem x.property y.property
      rw [h] at h4
      simpa using h4
  have hm2 : ∀ u : M ⧸ (F ∙ ℓ), u ≠ 0 → mult (P.map (Submodule.map π)) u ≤ 2 := by
    intro u hu
    obtain ⟨v, rfl⟩ := hπs u
    have hv0 : v ≠ 0 := fun h => hu (by rw [h, map_zero])
    have hvl : v + ℓ ≠ 0 := fun h => hu (by
      have h3 : π (v + ℓ) = 0 := by rw [h, map_zero]
      rwa [map_add, hπℓ, add_zero] at h3)
    rw [hmultπ]
    have h3 := hle1 v hv0
    have h4 := hle1 (v + ℓ) hvl
    omega
  obtain ⟨v, hvT⟩ := exists_not_mem T (by rw [hT, hM]; omega)
  have hvlT : v + ℓ ∉ T := fun h => hvT (by
    have h3 := T.sub_mem h hℓT
    simpa using h3)
  have hπv : π v ≠ 0 := by
    intro h
    rcases hπ0 v h with h | h
    · exact hvT (h ▸ T.zero_mem)
    · exact hvT (h ▸ hℓT)
  have hex : mult (P.map (Submodule.map π)) (π v) = 2 := by
    rw [hmultπ, h1 v hvT, h1 _ hvlT]
  have hpc := partition_card T P hP h1 h0
  rw [hT, hM, hq] at hpc
  have e1 : 2 ^ (m + r + 1) = 2 * 2 ^ (m + r) := pow_succ' 2 (m + r)
  have e2 : 2 ^ (r + 2) ≤ 2 ^ (m + r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e3 : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  have e4 : 2 ^ 2 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨h, hh⟩ : ∃ h, 2 ^ r = h + 1 := ⟨2 ^ r - 1, by omega⟩
  rw [hh, Nat.add_sub_cancel] at hpc
  have hn3 : 3 ≤ Multiset.card P := by
    by_contra hc
    have h3 : Multiset.card P * h ≤ 2 * h := Nat.mul_le_mul_right h (by omega)
    omega
  obtain ⟨c, hc⟩ : ∃ c, Multiset.card P = c + 1 := ⟨Multiset.card P - 1, by omega⟩
  have hB : boundB (Nat.card F) (m + r) r = Multiset.card P := by
    unfold boundB
    rw [hq, hh, Nat.add_sub_cancel]
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_one_mul]
      omega
  have hU : boundU (Nat.card F) (m + r) r = c := by
    unfold boundU
    rw [hq, hh, Nat.add_sub_cancel]
    rw [hc, add_one_mul] at hpc
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_one_mul]
      omega
  have hl := lengths_of_multiset (K := K) hm (by omega) hlt hV (P.map (Submodule.map π))
    (fun W hW => (hSr W hW).ge) hm2 ⟨π v, hπv, hex⟩ (by rw [Multiset.card_map]; exact hn3)
  rw [Multiset.card_map] at hl
  refine ⟨?_, by rw [hB, hU, hc]⟩
  rw [hB]
  exact hl.1 (fun W hW => by rw [hSr W hW]; omega)

/-- Claim 3, constructive half (Lemma 6): a list of length `B - 2` in both classes, together
with the exact value of `B`. -/
theorem claim3 [Finite F] [Finite K] {m r : ℕ} (hq : Nat.card F = 2) (hm : finrank F K = m)
    (hr : 3 ≤ r) (hlt : r < m) (hmod : m % r = 1) :
    ∃ B' : ℕ, boundB (Nat.card F) (m + r) r = B' ∧
      2 * (2 ^ (m + r) - 1) = B' * (2 ^ r - 1) + 2 ∧
      B' - 2 ∈ nmdsLengths F K (m + r) ∧ B' - 2 ∈ daLengths F K (m + r) := by
  classical
  obtain ⟨V, _, _, _, hV⟩ := exists_field_ext F (m + r) (by omega)
  have hmd := Nat.div_add_mod m r
  obtain ⟨T, P, hT, hP, h1, h0⟩ := hole_partition (F := F) r (r + 1) (by omega) (by omega)
    (m / r) V (by rw [hV]; omega)
  obtain ⟨A, hA⟩ := small_space F (V := T) (d := r) (by omega)
  obtain ⟨S', hS'⟩ : ∃ S' : Submodule F V, S' = A.map T.subtype := ⟨_, rfl⟩
  have hS'r : finrank F S' = r := by rw [hS', Submodule.finrank_map_subtype_eq, hA]
  have hS'T : S' ≤ T := by rw [hS']; exact Submodule.map_subtype_le T A
  obtain ⟨S, hS⟩ : ∃ S : Multiset (Submodule F V), S = P + P + {T} + {S'} := ⟨_, rfl⟩
  have hdim : ∀ W ∈ S, r ≤ finrank F W ∧ finrank F W ≤ m := by
    intro W hW
    simp only [hS, Multiset.mem_add, Multiset.mem_singleton] at hW
    rcases hW with ((h | h) | h) | h
    · rw [hP W h]; omega
    · rw [hP W h]; omega
    · rw [h, hT]; omega
    · rw [h, hS'r]; omega
  have hm2 : ∀ v : V, v ≠ 0 → mult S v ≤ 2 := by
    intro v hv
    rw [hS, mult_add, mult_add, mult_add, mult_singleton, mult_singleton]
    by_cases hvT : v ∈ T
    · rw [h0 v hvT hv, if_pos hvT]
      split_ifs <;> omega
    · rw [h1 v hvT, if_neg hvT, if_neg (fun h => hvT (hS'T h))]
  obtain ⟨v, hvT⟩ := exists_not_mem T (by rw [hT, hV]; omega)
  have hv0 : v ≠ 0 := fun h => hvT (h ▸ T.zero_mem)
  have hex : mult S v = 2 := by
    rw [hS, mult_add, mult_add, mult_add, mult_singleton, mult_singleton, h1 v hvT,
      if_neg hvT, if_neg (fun h => hvT (hS'T h))]
  have hpc := partition_card T P hP h1 h0
  rw [hT, hV, hq] at hpc
  have e4 : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  obtain ⟨h, hh⟩ : ∃ h, 2 ^ r = h + 1 := ⟨2 ^ r - 1, by omega⟩
  have e5 : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
  have e6 : 2 ^ (r + 1) < 2 ^ (m + r) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [hh, Nat.add_sub_cancel] at hpc
  have hP1 : 1 ≤ Multiset.card P := by
    by_contra hc
    have h3 : Multiset.card P = 0 := by omega
    rw [h3, zero_mul, zero_add] at hpc
    omega
  have hcard : Multiset.card S = 2 * Multiset.card P + 2 := by
    rw [hS, Multiset.card_add, Multiset.card_add, Multiset.card_add, Multiset.card_singleton,
      Multiset.card_singleton]
    omega
  have hl := lengths_of_multiset (K := K) hm (by omega) hlt hV S (fun W hW => (hdim W hW).1)
    hm2 ⟨v, hv0, hex⟩ (by omega)
  rw [hcard] at hl
  have e7 : (2 * Multiset.card P + 4) * h = 2 * (Multiset.card P * h) + 4 * h := by ring
  have e8 : 2 * Multiset.card P + 4 - 2 = 2 * Multiset.card P + 2 := by omega
  refine ⟨2 * Multiset.card P + 4, ?_, ?_, ?_, ?_⟩
  · unfold boundB
    rw [hq, hh, Nat.add_sub_cancel]
    apply Nat.div_eq_of_lt_le
    · omega
    · have e9 : (2 * Multiset.card P + 4 + 1) * h = 2 * (Multiset.card P * h) + 5 * h := by
        ring
      omega
  · rw [hh, Nat.add_sub_cancel]
    omega
  · rw [e8]
    exact hl.1 (fun W hW => (hdim W hW).2)
  · rw [e8]
    refine hl.2 ⟨T, ?_, by rw [hT]⟩
    rw [hS]
    simp

end Assemble

/-- **Partial result** (what `proof.md` proves).  Fractional dimension `k = m + r` with
`1 ≤ r < m` (so `m < k < 2m`), `q = |F|`, `m = [K : F]`.

Covered:
* both maxima exist (both length sets are nonempty and bounded above);
* if `r ∣ m`: the NMDS maximum is `B` and every dually AMDS length is `< B`;
  for `r = 1` moreover the dually AMDS maximum is `U = B - q`;
* if `q = 2`, `r > 1`, `r ∣ m + 1`: the NMDS maximum is `B = U + 1` and every dually AMDS
  length is `< B`;
* if `q = 2`, `r ≥ 3`, `m ≡ 1 (mod r)`: both maxima equal `B - 2`.

Not covered: other residues of `m` mod `r`, field sizes `q > 2` with `r ∤ m`, the exact
dually AMDS maximum when `r ≥ 2`, `r ∣ m`, and all of `k ≥ 2m` (including the source's
Example 5.13).  The full classification asked for in the source remains open. -/
theorem main_theorem [Finite F] [Finite K] (m r : ℕ) (hm : finrank F K = m)
    (hr : 1 ≤ r) (hrm : r < m) :
    let q := Nat.card F
    let k := m + r
    let B := boundB q k r
    let U := boundU q k r
    ((nmdsLengths F K k).Nonempty ∧ BddAbove (nmdsLengths F K k) ∧
      (daLengths F K k).Nonempty ∧ BddAbove (daLengths F K k)) ∧
    (r ∣ m →
      IsGreatest (nmdsLengths F K k) B ∧ (∀ n ∈ daLengths F K k, n < B) ∧
      (r = 1 → IsGreatest (daLengths F K k) U ∧ U = B - q)) ∧
    (q = 2 → 1 < r → r ∣ m + 1 →
      IsGreatest (nmdsLengths F K k) B ∧ B = U + 1 ∧ (∀ n ∈ daLengths F K k, n < B)) ∧
    (q = 2 → 3 ≤ r → m % r = 1 →
      IsGreatest (nmdsLengths F K k) (B - 2) ∧ IsGreatest (daLengths F K k) (B - 2)) := by
  have hb (n : ℕ) (C : Submodule F (Fin n → K)) (hc : finrank F C = m + r)
      (ha : IsAMDS F K C) := amds_bound F K hm hr hrm C hc ha
  refine ⟨⟨?_, ⟨boundB (Nat.card F) (m+r) r, ?_⟩, ?_, ⟨boundB (Nat.card F) (m+r) r, ?_⟩⟩, ?_⟩
  · exact ⟨3, nmds_three F K hm hr hrm⟩
  · rintro n ⟨C, hc, h⟩
    exact hb n C hc h.1
  · exact ⟨3, da_three F K hm hr hrm⟩
  · rintro n ⟨C, hc, h⟩
    exact hb n C hc h.1
  · have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    refine ⟨?_, ?_, ?_⟩
    · intro hdvd
      obtain ⟨hmem, hBeq⟩ := claim1_nmds (K := K) hm hr hrm hdvd
      refine ⟨⟨hmem, ?_⟩, ?_, ?_⟩
      · rintro n ⟨C, hc, h⟩
        exact hb n C hc h.1
      · rintro n ⟨C, hc, hda⟩
        exact lt_of_le_of_lt (da_bound F K hm hr hrm C hc hda)
          (U_lt_B _ _ _ _ hBeq hq2 (by omega))
      · intro hr1
        subst hr1
        obtain ⟨h1, h2⟩ := claim1_da (K := K) hm hrm
        refine ⟨⟨h1, ?_⟩, h2⟩
        rintro n ⟨C, hc, hda⟩
        exact da_bound F K hm le_rfl hrm C hc hda
    · intro hq hr1 hdvd
      obtain ⟨hmem, hBU⟩ := claim2 (K := K) hq hm hr1 hrm hdvd
      refine ⟨⟨hmem, ?_⟩, hBU, ?_⟩
      · rintro n ⟨C, hc, h⟩
        exact hb n C hc h.1
      · rintro n ⟨C, hc, hda⟩
        have h3 := da_bound F K hm hr hrm C hc hda
        have h4 : boundB (Nat.card F) (m + r) r = boundU (Nat.card F) (m + r) r + 1 := hBU
        have h5 : n < boundB (Nat.card F) (m + r) r := by omega
        exact h5
    · intro hq hr3 hmod
      obtain ⟨B', hB', hBeq, hn, hd⟩ := claim3 (K := K) hq hm hr3 hrm hmod
      have hup : ∀ (n : ℕ) (C : Submodule F (Fin n → K)), finrank F C = m + r →
          IsAMDS F K C → n ≤ B' - 2 := by
        intro n C hc ha
        have h3 := amds_bound_binary hq hm hr3 hrm B' hBeq C hc ha
        omega
      have hBB : boundB (Nat.card F) (m + r) r - 2 = B' - 2 := by rw [hB']
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hBB]; exact hn
      · rintro n ⟨C, hc, h⟩
        rw [hBB]
        exact hup n C hc h.1
      · rw [hBB]; exact hd
      · rintro n ⟨C, hc, h⟩
        rw [hBB]
        exact hup n C hc h.1

/-! ## Sanity lemmas -/

/-- (a) The hypotheses are satisfiable: `GF(2^4)` over `GF(2)` with `r = 3` (the triple
`(2,4,7)`) meets them, and an NMDS code exists there. -/
theorem sanity_hypotheses :
    Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧ 1 ≤ 3 ∧ 3 < 4 ∧
      (nmdsLengths (ZMod 2) (GaloisField 2 4) 7).Nonempty ∧
      (daLengths (ZMod 2) (GaloisField 2 4) 7).Nonempty := by
  have hm := GaloisField.finrank 2 (n := 4) (by decide)
  have h := (main_theorem (ZMod 2) (GaloisField 2 4) 4 3 hm (by decide) (by decide)).1
  exact ⟨hm, by decide, by decide, h.1, h.2.2.1⟩

/-- (b) Bound values from `compute/results.md`: `(q,m,k) = (2,2,3)` gives NMDS lower 14 and
dually AMDS upper 12; `(2,3,5)`: 20 and 19; `(2,4,6)`: 42 and 40; `(2,4,7)`: 34 and 35;
`(3,2,3)`: 26 and 23. -/
theorem sanity_bounds :
    boundB 2 3 1 = 14 ∧ boundU 2 3 1 = 12 ∧
    boundB 2 5 2 = 20 ∧ boundU 2 5 2 = 19 ∧
    boundB 2 6 2 = 42 ∧ boundU 2 6 2 = 40 ∧
    boundB 2 7 3 = 36 ∧ boundB 2 7 3 - 2 = 34 ∧ boundU 2 7 3 = 35 ∧
    boundB 3 3 1 = 26 ∧ boundU 3 3 1 = 23 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [boundB, boundU] <;> norm_num

/-- (b) `(2,2,3)`: NMDS maximum 14 and dually AMDS maximum 12 (results.md table; the review
confirmed both by exhaustive search). -/
theorem sanity_223 :
    IsGreatest (nmdsLengths (ZMod 2) (GaloisField 2 2) 3) 14 ∧
    IsGreatest (daLengths (ZMod 2) (GaloisField 2 2) 3) 12 := by
  have h := (main_theorem (ZMod 2) (GaloisField 2 2) 2 1
    (GaloisField.finrank 2 (by decide)) (by decide) (by decide)).2.1 (one_dvd _)
  have hq : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [hq] at h
  exact ⟨h.1, (h.2.2 rfl).1⟩

/-- (b) `(2,4,7)`: both maxima are 34 (claim 3 of `proof.md`, consistent with the bounds
`34 ≤ ·`, `· ≤ 35` in results.md). -/
theorem sanity_247 :
    IsGreatest (nmdsLengths (ZMod 2) (GaloisField 2 4) 7) 34 ∧
    IsGreatest (daLengths (ZMod 2) (GaloisField 2 4) 7) 34 := by
  have hq : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  have h := (main_theorem (ZMod 2) (GaloisField 2 4) 4 3
    (GaloisField.finrank 2 (by decide)) (by decide) (by decide)).2.2.2 hq le_rfl (by decide)
  rw [hq] at h
  exact h

/-- (b) Definitions on a tiny case: the full space `K¹` (dimension `m`) has `d₁ = 1`. -/
theorem sanity_genWeight_full :
    genWeight (ZMod 2) (GaloisField 2 2) (⊤ : Submodule (ZMod 2) (Fin 1 → GaloisField 2 2)) 1
      = 1 := by
  set F := ZMod 2
  set K := GaloisField 2 2
  -- the line spanned by the all-ones word is a one-dimensional subspace with support `{0}`
  set x : Fin 1 → K := fun _ => 1 with hx
  have hx0 : x ≠ 0 := by
    intro h
    have : x 0 = 0 := by rw [h]; rfl
    simp only [hx] at this
    exact one_ne_zero this
  have hspan : finrank F (F ∙ x) = 1 := finrank_span_singleton hx0
  have hsupp : subspaceSupport F K (F ∙ x) = Set.univ := by
    refine Set.eq_univ_of_forall fun i => ⟨x, Submodule.mem_span_singleton_self x, ?_⟩
    simpa only [hx] using (one_ne_zero : (1 : K) ≠ 0)
  have hcard : (subspaceSupport F K (F ∙ x)).ncard = 1 := by
    rw [hsupp, Set.ncard_univ]
    simp
  -- hence `d₁ ≤ 1`
  have hle : genWeight F K (⊤ : Submodule F (Fin 1 → K)) 1 ≤ 1 := by
    exact (genWeight_le_of_mem F K le_top hspan).trans hcard.le
  -- and `d₁ ≠ 0`, because every one-dimensional subspace has nonempty support
  have hne : genWeight F K (⊤ : Submodule F (Fin 1 → K)) 1 ≠ 0 := by
    intro h
    rcases Nat.sInf_eq_zero.mp h with hmem | hempty
    · obtain ⟨D, -, hD, hDcard⟩ := hmem
      have := one_le_ncard_subspaceSupport F K hD le_rfl
      omega
    · have : (1 : ℕ) ∈ {s | ∃ D : Submodule F (Fin 1 → K), D ≤ ⊤ ∧ finrank F D = 1 ∧
          (subspaceSupport F K D).ncard = s} := ⟨F ∙ x, le_top, hspan, hcard⟩
      rw [hempty] at this
      exact this
  exact le_antisymm hle (Nat.one_le_iff_ne_zero.mpr hne)

end P056

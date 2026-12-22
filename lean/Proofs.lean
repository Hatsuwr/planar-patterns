import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/- Patterns.Base -/
section
open Finset
noncomputable section
namespace PlanarPatterns

/-! The projection must be injective on the whole lift.
    The next modules establish its existence and prove the fixed-cap theorem. -/

variable {ι : Type}
abbrev Point (ι : Type) := (ι → ℂ) × ℂ
abbrev Pair (ι : Type) := (ι → ℂ) × (ι → ℂ)

def lift (b : Pair ι) (h : ℂ) : Point ι :=
  (fun i => (1 - h) * b.1 i + h * b.2 i, h)

def host (B : Finset (Pair ι)) (P : Finset ℂ) : Set (Point ι) :=
  {y | ∃ b ∈ B, ∃ h ∈ P, lift b h = y}

open scoped Classical in
def copy (L : Point ι →ₗ[ℂ] ℂ) (P : Finset ℂ) (b : Pair ι) : Finset ℂ :=
  P.image (fun h => L (lift b h))

variable {B : Finset (Pair ι)} {P : Finset ℂ} {L : Point ι →ₗ[ℂ] ℂ}

theorem affine_lift (b : Pair ι) (h : ℂ) :
    L (lift b h) = L (lift b 0) + h * (L (lift b 1) - L (lift b 0)) := by
  have id : lift b h = lift b 0 + h • (lift b 1 - lift b 0) := by
    apply Prod.ext
    · funext i
      simp [lift]
      ring
    · simp [lift]
  rw [id, map_add, map_smul, map_sub, smul_eq_mul]

theorem nonzero_slope (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P)
    (hi : Set.InjOn L (host B P)) {b : Pair ι} (hb : b ∈ B) :
    L (lift b 1) - L (lift b 0) ≠ 0 := by
  intro he
  have eq := hi (show lift b 1 ∈ host B P from ⟨b,hb,1,h1,rfl⟩)
    (show lift b 0 ∈ host B P from ⟨b,hb,0,h0,rfl⟩) (sub_eq_zero.mp he)
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd eq)

theorem unlabelled_count (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P)
    (hi : Set.InjOn L (host B P)) :
    (B.image (copy L P)).card = B.card := by
  classical
  apply Finset.card_image_of_injOn
  intro b hb c hc he
  have same (h : ℂ) (hh : h ∈ P) : lift b h = lift c h := by
    have hx : L (lift b h) ∈ copy L P c := by
      rw [← he]
      exact mem_image.mpr ⟨h,hh,rfl⟩
    obtain ⟨k,hk,hv⟩ := mem_image.mp hx
    have e : lift c k = lift b h :=
      hi ⟨c,hc,k,hk,rfl⟩ ⟨b,hb,h,hh,rfl⟩ hv
    have kh : k = h := congrArg Prod.snd e
    subst k
    exact e.symm
  apply Prod.ext
  · simpa [lift] using congrArg Prod.fst (same 0 h0)
  · simpa [lift] using congrArg Prod.fst (same 1 h1)

theorem largest_class {X T : Type} [DecidableEq T] (s : Finset X) (f : X → T) (hs : s.Nonempty) :
    ∃ B : Finset X, B ⊆ s ∧ (∀ x ∈ B, ∀ y ∈ B, f x = f y) ∧
      s.card ≤ (s.image f).card * B.card := by
  classical
  let g := fun j => (s.filter (fun i => f i = j)).card
  obtain ⟨j,_,hj⟩ := exists_max_image (s.image f) g (hs.image f)
  refine ⟨s.filter (fun i => f i = j), filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · have he := sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
        (fun i hi => mem_image_of_mem f hi) (fun _ => (1 : ℕ))
    have eq : ∑ j ∈ s.image f, g j = s.card := by simpa [g] using he
    have hl := sum_le_card_nsmul (s.image f) g (g j) hj
    rw [eq, smul_eq_mul] at hl
    exact hl

variable [Fintype ι]

def sq (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)
def chord (x y : ι → ℂ) (t : ℝ) : ι → ℂ :=
  fun i => (1 - (t : ℂ)) * x i + t * y i

theorem chord_identity (x y : ι → ℂ) (t : ℝ) :
    sq (chord x y t) = (1-t)*sq x + t*sq y - t*(1-t)*sq (x-y) := by
  unfold sq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [chord, Complex.normSq_apply]
  ring

theorem sphere_chord {x y : ι → ℂ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (hy : sq y = sq x) (hc : sq (chord x y t) = sq x) : x = y := by
  rw [chord_identity,hy] at hc
  have eq : t*(1-t)*sq (x-y) = 0 := by linarith
  have hz : sq (x-y) = 0 :=
    (mul_eq_zero.mp eq).resolve_left (mul_pos ht (sub_pos.mpr hu)).ne'
  unfold sq at hz
  have all0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Complex.normSq_nonneg ((x-y) i))).mp hz
  funext i
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (all0 i (mem_univ i)))

def realGram (x y : ι → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).re + (x i).im * (y i).im)
def imagGram (x y : ι → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).im - (x i).im * (y i).re)

def gram (b : Pair ι) : ℝ × ℝ × ℝ × ℝ :=
  (sq b.1, sq b.2, realGram b.1 b.2, imagGram b.1 b.2)

def evaluate (h : ℂ) (g : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Complex.normSq (1-h) * g.1 + Complex.normSq h * g.2.1 +
  2 * (h.re - Complex.normSq h) * g.2.2.1 - 2 * h.im * g.2.2.2

theorem gram_identity (b : Pair ι) (h : ℂ) :
    sq (lift b h).1 = evaluate h (gram b) := by
  simp only [evaluate, gram, sq, lift, realGram, imagGram, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.normSq_apply]
  ring

/-- The quantitative construction, before projection. Each injective
    complex-linear projection yields the stated number of direct copies. -/
theorem gram_class (X : Finset (ι → ℂ)) (hn : X.Nonempty)
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) :
    ∃ S : Finset (Pair ι), S ⊆ X ×ˢ X ∧
     (∀ h : ℂ, ∀ b ∈ S, ∀ c ∈ S, sq (lift b h).1 = sq (lift c h).1) ∧
     (∀ π : Point ι →ₗ[ℂ] ℂ, Set.InjOn π (host S P) →
       X.card * X.card ≤ ((X ×ˢ X).image gram).card * (S.image (copy π P)).card ∧
       ∀ b ∈ S, ∃ a v : ℂ, v ≠ 0 ∧ ∀ h, π (lift b h) = a + h * v) := by
  obtain ⟨S,hs,he,hc⟩ := largest_class (X ×ˢ X) gram (hn.product hn)
  refine ⟨S,hs,?_,?_⟩
  · intro h b hb c hh
    rw [gram_identity, gram_identity, he b hb c hh]
  · intro π hi
    constructor
    · rw [unlabelled_count h0 h1 hi]
      rw [card_product] at hc
      exact hc
    · intro b hb
      exact ⟨π (lift b 0), π (lift b 1) - π (lift b 0),
        nonzero_slope h0 h1 hi hb, fun h => affine_lift b h⟩

end PlanarPatterns
end
end

/- Patterns.Projection -/
section
open Filter Finset
noncomputable section
namespace PlanarPatterns

/-- An oriented planar area, with one vertex at the origin. -/
def area (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

theorem quad_avoid (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ t : ℝ in atTop, a*t^2 + b*t + c ≠ 0 := by
  by_contra bad
  rw [not_eventually, frequently_atTop] at bad
  push_neg at bad
  obtain ⟨x,_,hx⟩ := bad 0
  obtain ⟨y,hyx,hy⟩ := bad (x+1)
  obtain ⟨z,hzy,hz⟩ := bad (y+1)
  have aux (u v : ℝ) (hu : a*u^2 + b*u + c = 0) (hv : a*v^2 + b*v + c = 0)
      (hne : u ≠ v) : a*(u+v)+b = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(a*(u+v)+b) = 0 by linear_combination hu - hv)).resolve_left
    exact sub_ne_zero.mpr hne
  have h1 := aux x y hx hy (by linarith)
  have h2 := aux x z hx hz (by linarith)
  have ha := (mul_eq_zero.mp (show a*(y-z) = 0 by linear_combination h1 - h2)).resolve_right
    (show y-z ≠ 0 by linarith)
  simp [ha] at h1
  simp [ha,h1] at hx
  simp [ha,h1,hx] at h

variable {ι : Type}
abbrev Form (ι : Type) := Point ι →ₗ[ℂ] ℂ

theorem unit_form {v : Point ι} (hv : v ≠ 0) : ∃ L : Form ι, L v = 1 := by
  by_cases ht : v.2 = 0
  · have h : ∃ i, v.1 i ≠ 0 := by
      by_contra! h
      exact hv (Prod.ext (funext h) ht)
    obtain ⟨i,hi⟩ := h
    let M : Form ι := (LinearMap.proj i).comp (LinearMap.fst ℂ (ι → ℂ) ℂ)
    exact ⟨(v.1 i)⁻¹ • M, show (v.1 i)⁻¹ * v.1 i = 1 from inv_mul_cancel₀ hi⟩
  · exact ⟨v.2⁻¹ • (LinearMap.snd ℂ (ι → ℂ) ℂ),
      show v.2⁻¹ * v.2 = 1 from inv_mul_cancel₀ ht⟩

theorem detects_noncollinear {v w : Point ι} (hv : v ≠ 0)
    (hw : ¬ ∃ t : ℝ, w = (t : ℂ) • v) :
    ∃ L : Form ι, area (L v) (L w) ≠ 0 := by
  obtain ⟨L,hL⟩ := unit_form hv
  by_cases h : (L w).im = 0
  · have hn : w - (L w) • v ≠ 0 := by
      intro he
      have hh : (((L w).re : ℝ) : ℂ) = L w := Complex.ext rfl (by simp [h])
      exact hw ⟨(L w).re, by rw [hh]; exact sub_eq_zero.mp he⟩
    obtain ⟨M,hM⟩ := unit_form hn
    rw [map_sub, map_smul, smul_eq_mul, mul_comm] at hM
    refine ⟨L + Complex.I • (M - M v • L), ?_⟩
    simp [area, hL, hM, h]
  · exact ⟨L, by simp [area,hL,h]⟩

def Good (L : Form ι) (p : Point ι × Point ι) := area (L p.1) (L p.2) ≠ 0

theorem generic_line (L M : Form ι) (p : Point ι × Point ι)
    (hp : Good L p ∨ Good M p) :
    ∀ᶠ t : ℝ in atTop, Good (L + (t : ℂ) • M) p := by
  let a := area (M p.1) (M p.2)
  let b := area (L p.1) (M p.2) + area (M p.1) (L p.2)
  let c := area (L p.1) (L p.2)
  have h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := hp.elim (fun h => .inr (.inr h)) Or.inl
  filter_upwards [quad_avoid a b c h] with t ht
  unfold Good
  convert ht using 2
  simp [area,a,b,c]
  ring

theorem generic_form (S : Finset (Point ι × Point ι)) :
    ∃ L : Form ι, ∀ p ∈ S, (∃ M, Good M p) → Good L p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨L,hL⟩ := ih
    by_cases h : ∃ M, Good M a
    · obtain ⟨M,hM⟩ := h
      have ha : ∀ᶠ t : ℝ in atTop, ∀ p ∈ insert a S,
          (∃ N, Good N p) → Good (L + (t : ℂ) • M) p := by
        rw [eventually_all_finset]
        intro p hp
        by_cases hn : ∃ N, Good N p
        · have hg : Good L p ∨ Good M p := by
            rcases mem_insert.mp hp with rfl|hs
            · exact Or.inr hM
            · exact Or.inl (hL p hs hn)
          exact (generic_line L M p hg).mono fun _ he _ => he
        · exact Eventually.of_forall fun _ hh => (hn hh).elim
      obtain ⟨t,ht⟩ := ha.exists
      exact ⟨_,ht⟩
    · refine ⟨L, fun p hp hx => ?_⟩
      rcases mem_insert.mp hp with rfl|hs
      · exact (h hx).elim
      · exact hL p hs hx

/-- A finite projection reflecting all real lines and all coincidences. -/
theorem projection (S : Finset (Point ι)) :
    ∃ L : Form ι, Set.InjOn L ↑S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ z ∈ S, (∃ t : ℝ, L z - L x = (t : ℂ) * (L y - L x)) →
      ∃ t : ℝ, z - x = (t : ℂ) • (y - x) := by
  classical
  let V := (S ×ˢ S).image (fun p => p.2 - p.1)
  let U := V ∪ V.image (fun v => Complex.I • v)
  obtain ⟨L,hl⟩ := generic_form (V ×ˢ U)
  have hv (x y : Point ι) (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ V :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  refine ⟨L, ?_, ?_⟩
  · intro x hx y hy he
    by_contra hn
    obtain ⟨M,hM⟩ := unit_form (sub_ne_zero.mpr hn)
    have hm := hv y x hy hx
    have hc := hl (x-y,Complex.I • (x-y))
      (mem_product.mpr ⟨hm,mem_union_right _ (mem_image_of_mem _ hm)⟩)
      ⟨M,by simp [Good,area,hM]⟩
    simp [Good,area,map_sub,he] at hc
  · intro x hx y hy hxy z hz he
    by_contra hn
    have h := hl (y-x,z-x) (mem_product.mpr ⟨hv x y hx hy,mem_union_left _ (hv x z hx hz)⟩)
      (detects_noncollinear (sub_ne_zero.mpr (Ne.symm hxy)) hn)
    obtain ⟨t,ht⟩ := he
    apply h
    change area (L (y-x)) (L (z-x)) = 0
    rw [map_sub, map_sub, ht]
    simp [area]
    ring

end PlanarPatterns
end
end

/- Patterns.Cap -/
section
open Filter Finset
noncomputable section
namespace PlanarPatterns
variable {ι : Type}

/-- Real lines are parametrized with a real scalar, even in the complex plane. -/
def Straight (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z ∈ S, ∃ t : ℝ, z-x = (t : ℂ)*(y-x)

def Cap (P : Finset ℂ) (m : ℕ) : Prop := ∀ S ⊆ P, Straight S → S.card < m

theorem line_test (x y z : ℂ) (h : ∃ t : ℝ, z-x = (t : ℂ)*(y-x)) :
    area (y-x) (z-x) = 0 := by
  obtain ⟨t,ht⟩ := h
  rw [ht]
  simp [area]
  ring

def parabola (t : ℝ) : ℂ := ⟨t,t^2⟩

theorem off_lines (X : Finset ℂ) :
    ∃ z : ℂ, z ∉ X ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → area (y-x) (z-x) ≠ 0 := by
  have ha : ∀ᶠ t : ℝ in atTop, ∀ x ∈ X, parabola t ≠ x := by
    rw [eventually_all_finset]
    intro x _
    filter_upwards [eventually_gt_atTop x.re] with t ht he
    exact ht.ne (congrArg Complex.re he.symm)
  have hb : ∀ᶠ t : ℝ in atTop, ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      area (y-x) (parabola t-x) ≠ 0 := by
    rw [eventually_all_finset]
    intro x _
    rw [eventually_all_finset]
    intro y _
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ hn => (hn h).elim)
    have hn : (y-x).re ≠ 0 ∨ -(y-x).im ≠ 0 ∨ -area (y-x) x ≠ 0 := by
      by_contra! hh
      have hz : y-x = 0 := Complex.ext hh.1 (neg_eq_zero.mp hh.2.1)
      exact h (sub_eq_zero.mp hz).symm
    filter_upwards [quad_avoid _ _ _ hn] with t ht _ he
    apply ht
    unfold area parabola at *
    simp only [Complex.sub_re, Complex.sub_im] at *
    linear_combination he
  obtain ⟨t,ht,hu⟩ := (ha.and hb).exists
  exact ⟨parabola t,fun h => ht _ h rfl,hu⟩

theorem pad_one {X : Finset ℂ} {m : ℕ} (hm : 3 ≤ m) (hc : Cap X m) :
    ∃ Y : Finset ℂ, X ⊆ Y ∧ Y.card = X.card+1 ∧ Cap Y m := by
  classical
  obtain ⟨z,hz,ha⟩ := off_lines X
  refine ⟨insert z X,subset_insert _ _,card_insert_of_not_mem hz,?_⟩
  intro S hs h
  by_cases ht : z ∈ S
  · have he : S.erase z ⊆ X := by
      intro x hx
      exact (mem_insert.mp (hs (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    have hcard : (S.erase z).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      apply Classical.byContradiction
      intro hxy
      exact ha x (he hx) y (he hy) hxy
        (line_test _ _ _ (h x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy z ht))
    rw [card_erase_of_mem ht] at hcard
    omega
  · apply hc S _ h
    intro x hx
    have hne : x ≠ z := by rintro rfl; exact ht hx
    exact (mem_insert.mp (hs hx)).resolve_left hne

theorem pad {X : Finset ℂ} {m n : ℕ} (hm : 3 ≤ m) (hc : Cap X m) (hn : X.card ≤ n) :
    ∃ Y : Finset ℂ, X ⊆ Y ∧ Y.card = n ∧ Cap Y m := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨X,Subset.rfl,rfl,hc⟩
  | succ n _ ih =>
    obtain ⟨Y,hy,he,hh⟩ := ih
    obtain ⟨Z,hz,hc',hh'⟩ := pad_one hm hh
    exact ⟨Z,hy.trans hz,hc'.trans (by rw [he]),hh'⟩

variable [Fintype ι]

theorem sphere_line {x y z : ι → ℂ} (hxy : x ≠ y) (hy : sq y = sq x)
    (hz : sq z = sq x) (t : ℝ) (ht : z-x = (t : ℂ) • (y-x)) :
    z = x ∨ z = y := by
  have hn : sq (x-y) ≠ 0 := by
    intro he
    have hall := (sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (univ : Finset ι)) => Complex.normSq_nonneg ((x-y) i))).mp he
    exact hxy (funext (fun i => sub_eq_zero.mp (Complex.normSq_eq_zero.mp (hall i (mem_univ _)))))
  have hv : z = chord x y t := by
    rw [sub_eq_iff_eq_add.mp ht]
    funext i
    simp [chord]
    ring
  rw [hv,chord_identity,hy] at hz
  have eq : t*(1-t)*sq (x-y) = 0 := by linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right hn) with he|he
  · left
    exact sub_eq_zero.mp (by simpa only [he,Complex.ofReal_zero,zero_smul] using ht)
  · right
    have h1 : t = 1 := by linarith
    simpa [h1] using ht

/-- Within a height the slice is spherical. A line with two points at
one height stays there. Every other line injects into the height set. -/
theorem cap_lift {P : Finset ℂ} {m : ℕ} (hm : 3 ≤ m) (hp : Cap P m)
    (S : Finset (Point ι)) (hs : ∀ x ∈ S, x.2 ∈ P)
    (hn : ∀ x ∈ S, ∀ y ∈ S, x.2 = y.2 → sq x.1 = sq y.1)
    (hl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ z ∈ S, ∃ t : ℝ, z-x = (t : ℂ) • (y-x)) :
    S.card < m := by
  classical
  by_cases hi : Set.InjOn Prod.snd (↑S : Set (Point ι))
  · rw [← card_image_of_injOn hi]
    apply hp _ (image_subset_iff.mpr hs)
    intro u hu v hv huv w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨t,ht⟩ := hl x hx y hy (fun he => huv (congrArg Prod.snd he)) z hz
    exact ⟨t,congrArg Prod.snd ht⟩
  · unfold Set.InjOn at hi
    push_neg at hi
    obtain ⟨x,hx,y,hy,he,hxy⟩ := hi
    have hsub : S ⊆ {x,y} := by
      intro z hz
      obtain ⟨t,ht⟩ := hl x hx y hy hxy z hz
      have hsec : z.2-x.2 = (t : ℂ)*(y.2-x.2) := congrArg Prod.snd ht
      have hez : z.2 = x.2 := sub_eq_zero.mp (by rw [hsec,he,sub_self,mul_zero])
      have hne : x.1 ≠ y.1 := fun eq => hxy (Prod.ext eq he)
      rcases sphere_line hne (hn y hy x hx he.symm) (hn z hz x hx hez)
        t (congrArg Prod.fst ht) with h|h
      · exact mem_insert.mpr (Or.inl (Prod.ext h hez))
      · exact mem_insert_of_mem (mem_singleton.mpr (Prod.ext h (hez.trans he)))
    have hle := card_le_card hsub
    have hc : ({x,y} : Finset (Point ι)).card = 2 := by simp [hxy]
    omega

end PlanarPatterns
end
end

/- Patterns.Host -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

/-- A direct similarity with nonzero complex slope. -/
def Direct (P Q : Finset ℂ) : Prop :=
  ∃ a b : ℂ, b ≠ 0 ∧ Q = P.image (fun h => a + h*b)

/-- No unordered pair of points may occur in two chosen copies. -/
def Thin (C : Finset (Finset ℂ)) : Prop :=
  ∀ Q ∈ C, ∀ R ∈ C, Q ≠ R → (Q ∩ R).card ≤ 1

/-- Witnesses include the host and a family of distinct subsets. -/
def Realizes (P : Finset ℂ) (m n : ℕ) (C : Finset (Finset ℂ)) : Prop :=
  ∃ X : Finset ℂ, X.card = n ∧ Cap X m ∧ Thin C ∧ ∀ Q ∈ C, Q ⊆ X ∧ Direct P Q

def cloud {ι : Type} (B : Finset (Pair ι)) (P : Finset ℂ) : Finset (Point ι) :=
  (B ×ˢ P).image (fun p => lift p.1 p.2)

theorem mem_cloud {ι : Type} {B : Finset (Pair ι)} {P : Finset ℂ} {x : Point ι} :
    x ∈ cloud B P ↔ x ∈ host B P := by
  constructor
  · intro hx
    obtain ⟨⟨b,h⟩,hp,rfl⟩ := mem_image.mp hx
    exact ⟨b,(mem_product.mp hp).1,h,(mem_product.mp hp).2,rfl⟩
  · rintro ⟨b,hb,h,hh,rfl⟩
    exact mem_image.mpr ⟨(b,h),mem_product.mpr ⟨hb,hh⟩,rfl⟩

theorem thin_copies {ι : Type} {P : Finset ℂ} {B : Finset (Pair ι)} {L : Form ι}
    (hi : Set.InjOn L (host B P)) : Thin (B.image (copy L P)) := by
  intro Q hQ R hR hn
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hQ
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hR
  have common (z : ℂ) (hz : z ∈ copy L P b ∩ copy L P c) :
      ∃ h, L (lift b h) = z ∧ L (lift b h) = L (lift c h) := by
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    obtain ⟨h,hh,he⟩ := mem_image.mp hz1
    obtain ⟨k,hk,hk'⟩ := mem_image.mp hz2
    have heq := hi (show lift b h ∈ host B P from ⟨b,hb,h,hh,rfl⟩)
      (show lift c k ∈ host B P from ⟨c,hc,k,hk,rfl⟩) (he.trans hk'.symm)
    have heh : h = k := congrArg Prod.snd heq
    subst k
    exact ⟨h,he,congrArg L heq⟩
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨h,rfl,he⟩ := common x hx
  obtain ⟨k,rfl,hk⟩ := common y hy
  by_cases hh : h = k
  · rw [hh]
  exfalso
  apply hn
  unfold copy
  apply image_congr
  intro z _
  rw [affine_lift b h,affine_lift c h] at he
  rw [affine_lift b k,affine_lift c k] at hk
  change L (lift b z) = L (lift c z)
  rw [affine_lift b z,affine_lift c z]
  have hd := (mul_eq_zero.mp (show (h-k)*((L (lift b 1)-L (lift b 0))-
      (L (lift c 1)-L (lift c 0))) = 0 by linear_combination he - hk)).resolve_left (sub_ne_zero.mpr hh)
  rw [sub_eq_zero.mp hd] at he ⊢
  rw [add_right_cancel he]

variable {ι : Type} [Fintype ι] {P : Finset ℂ} {m n : ℕ}

/-- The lift lemma, including existence of the functional and exact-size padding. -/
theorem realize_lift (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m)
    (hp : Cap P m) (B : Finset (Pair ι))
    (hs : ∀ h ∈ P, ∀ b ∈ B, ∀ c ∈ B, sq (lift b h).1 = sq (lift c h).1)
    (hn : (cloud B P).card ≤ n) :
    ∃ C, Realizes P m n C ∧ C.card = B.card := by
  let S := cloud B P
  obtain ⟨L,hi,hl⟩ := projection S
  have inj : Set.InjOn L (host B P) :=
    fun _ hx _ hy => hi (mem_cloud.mpr hx) (mem_cloud.mpr hy)
  have hc : Cap (S.image L) m := by
    intro T ht ht'
    let U := S.filter (fun x => L x ∈ T)
    have hsub : U ⊆ S := filter_subset _ _
    have he : T = U.image L := by
      ext z
      constructor
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (ht hz)
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
      · intro hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hx).2
    have hcard : T.card = U.card := by
      rw [he,card_image_of_injOn (show Set.InjOn L ↑U from fun _ hx _ hy eq => hi (hsub hx) (hsub hy) eq)]
    rw [hcard]
    apply cap_lift hm hp U
    · intro x hx
      obtain ⟨b,_,h,hh,rfl⟩ := mem_cloud.mp (hsub hx)
      exact hh
    · intro x hx y hy heq
      obtain ⟨b,hb,h,hh,rfl⟩ := mem_cloud.mp (hsub hx)
      obtain ⟨c,hc,k,_,rfl⟩ := mem_cloud.mp (hsub hy)
      change h = k at heq
      subst k
      exact hs h hh b hb c hc
    · intro x hx y hy heq z hz
      apply hl x (hsub hx) y (hsub hy) heq z (hsub hz)
      exact ht' _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
        (fun he => heq (hi (hsub hx) (hsub hy) he)) _ (mem_filter.mp hz).2
  obtain ⟨X,hX,hsize,hcap⟩ := pad hm hc (card_image_le.trans hn)
  refine ⟨B.image (copy L P), ⟨X,hsize,hcap,thin_copies inj,?_⟩,unlabelled_count h0 h1 inj⟩
  intro Q hQ
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hQ
  constructor
  · intro z hz
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hz
    exact hX (mem_image_of_mem L (mem_cloud.mpr ⟨b,hb,h,hh,rfl⟩))
  · refine ⟨L (lift b 0),L (lift b 1)-L (lift b 0),nonzero_slope h0 h1 inj hb,?_⟩
    exact image_congr (fun h _ => affine_lift b h)

/-- Normalize using any two distinct points. All directly similar subsets pull back. -/
theorem normalize (P : Finset ℂ) (hsize : 2 ≤ P.card) (hc : Cap P m) :
    ∃ Q : Finset ℂ, (0 : ℂ) ∈ Q ∧ (1 : ℂ) ∈ Q ∧ Cap Q m ∧
      ∀ R, Direct Q R → Direct P R := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hsize
  let b := (y-x)⁻¹
  have hn : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hb : b ≠ 0 := inv_ne_zero hn
  let f := fun z : ℂ => (z-x)*b
  have hi : Function.Injective f := by
    intro u v huv
    exact sub_left_inj.mp (mul_right_cancel₀ hb huv)
  refine ⟨P.image f,mem_image.mpr ⟨x,hx,by simp [f]⟩,
    mem_image.mpr ⟨y,hy,by simp [f,b,hn]⟩,?_,?_⟩
  · intro S hs hl
    let T := P.filter (fun x => f x ∈ S)
    have he : S = T.image f := by
      ext z
      constructor
      · intro hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp (hs hz)
        exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hz⟩,rfl⟩
      · intro hz
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hu).2
    rw [he,card_image_of_injective _ hi]
    apply hc _ (filter_subset _ _)
    intro u hu v hv huv w hw
    obtain ⟨t,ht⟩ := hl _ (mem_filter.mp hu).2 _ (mem_filter.mp hv).2
      (fun eq => huv (hi eq)) _ (mem_filter.mp hw).2
    refine ⟨t,mul_right_cancel₀ hb ?_⟩
    unfold f at ht
    linear_combination ht
  · rintro R ⟨a,c,hc',rfl⟩
    refine ⟨a-x*b*c,b*c,mul_ne_zero hb hc',?_⟩
    rw [image_image]
    apply image_congr
    intro z _
    simp [f]
    ring

end PlanarPatterns
end
end

/- Patterns.Alphabet -/
section
open Filter Finset
noncomputable section
namespace PlanarPatterns

/-- All words on a finite alphabet, regarded as ordinary vectors. -/
def words {α : Type} [DecidableEq α] (A : Finset α) (d : ℕ) : Finset (Fin d → α) :=
  (univ : Finset (Fin d → A)).image (fun f i => (f i).val)

theorem card_words {α : Type} [DecidableEq α] (A : Finset α) (d : ℕ) :
    (words A d).card = A.card ^ d := by
  unfold words
  rw [card_image_of_injective]
  · simp [Fintype.card_fun]
  · intro x y h
    exact funext fun i => Subtype.ext (congrFun h i)

theorem mem_words {α : Type} [DecidableEq α] {A : Finset α} {d : ℕ} {x : Fin d → α} :
    x ∈ words A d ↔ ∀ i, x i ∈ A := by
  constructor
  · intro hx
    obtain ⟨f,_,rfl⟩ := mem_image.mp hx
    exact fun i => (f i).property
  · exact fun h => mem_image.mpr ⟨fun i => ⟨x i,h i⟩,mem_univ _,rfl⟩

variable {α : Type} [DecidableEq α] {d : ℕ}

def histogram (A : Finset α) (x : Fin d → α) : A → Fin (d+1) :=
  fun a => ⟨(univ.filter (fun i => x i = a.val)).card,
    Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))⟩

theorem count_sum {β : Type} [AddCommMonoid β] (A : Finset α) (x : Fin d → α)
    (hx : ∀ i, x i ∈ A) (f : α → β) :
    ∑ a : A, (histogram A x a).val • f a.val = ∑ i, f (x i) := by
  let u : Fin d → A := fun i => ⟨x i,hx i⟩
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := u)
    (fun _ _ => mem_univ _) (fun i => f (x i))]
  apply sum_congr rfl
  intro a _
  have ee : ∀ i, u i = a ↔ x i = a.val := fun _ => Subtype.ext_iff
  simp_rw [ee]
  rw [sum_congr (s₁ := univ.filter (fun i => x i = a.val)) rfl
    (g := fun _ => f a.val) (fun i hi => congrArg f (mem_filter.mp hi).2),sum_const]
  rfl

theorem count_product (A : Finset ℂ) (x : Fin d → ℂ) (hx : ∀ i, x i ∈ A) :
    ∏ a : A, a.val ^ (histogram A x a).val = ∏ i, x i := by
  let u : Fin d → A := fun i => ⟨x i,hx i⟩
  rw [← prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := u)
    (fun _ _ => mem_univ _) (fun i => x i)]
  apply prod_congr rfl
  intro a _
  have ee : ∀ i, u i = a ↔ x i = a.val := fun _ => Subtype.ext_iff
  simp_rw [ee]
  rw [prod_congr (s₁ := univ.filter (fun i => x i = a.val)) rfl
    (g := fun _ => a.val) (fun i hi => (mem_filter.mp hi).2),prod_const]
  rfl

def monomials (G : Finset ℂ) (j : ℕ) : Finset ℂ :=
  (words G j).image (fun x => ∏ i, x i)

def alphabet (G : Finset ℂ) (j : ℕ) : Finset ℂ :=
  (words (monomials G j) (2^j)).image (fun x => ∑ i, x i)

theorem monomials_size (G : Finset ℂ) (j : ℕ) :
    (monomials G j).card ≤ (j+1)^G.card := by
  let s := (univ : Finset (G → Fin (j+1)))
  have hc : s.card = (j+1)^G.card := by simp [s,Fintype.card_fun]
  rw [← hc]
  apply card_le_card_of_surjOn (fun f => ∏ a : G, a.val ^ (f a).val)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨histogram G x,mem_univ _,count_product _ x (mem_words.mp hx)⟩

theorem alphabet_size (G : Finset ℂ) (j : ℕ) :
    (alphabet G j).card ≤ (2^j+1)^((j+1)^G.card) := by
  let A := monomials G j
  let s := (univ : Finset (A → Fin (2^j+1)))
  have hc : s.card = (2^j+1)^A.card := by simp [s,Fintype.card_fun]
  apply le_trans _ (Nat.pow_le_pow_right (by positivity) (monomials_size G j))
  rw [← hc]
  apply card_le_card_of_surjOn (fun f => ∑ a : A, (f a).val • a.val)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨histogram A x,mem_univ _,count_sum _ x (mem_words.mp hx) (fun u => u)⟩

theorem mul_monomial {G : Finset ℂ} {j : ℕ} {u x : ℂ} (hu : u ∈ G)
    (hx : x ∈ monomials G j) : u*x ∈ monomials G (j+1) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨Fin.cons u f, mem_words.mpr ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hu
    | succ i => simpa using (mem_words.mp hf i)
  · rw [Fin.prod_univ_succ]
    simp

theorem mix {G : Finset ℂ} {j : ℕ} {u v x y : ℂ} (hu : u ∈ G) (hv : v ∈ G)
    (hx : x ∈ alphabet G j) (hy : y ∈ alphabet G j) :
    u*x + v*y ∈ alphabet G (j+1) := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
  unfold alphabet
  rw [pow_succ, mul_two]
  let w := Fin.append (fun i => u * f i) (fun i => v * g i)
  refine mem_image.mpr ⟨w,mem_words.mpr ?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => simpa [w] using mul_monomial hu (mem_words.mp hf i)
    | right i => simpa only [w,Fin.append_right] using mul_monomial hv (mem_words.mp hg i)
  · rw [Fin.sum_univ_add]
    simp only [w,Fin.append_left,Fin.append_right,mul_sum]

theorem alphabet_two (G : Finset ℂ) (h0 : (0 : ℂ) ∈ G) (h1 : (1 : ℂ) ∈ G)
    (j : ℕ) : 2 ≤ (alphabet G (j+1)).card := by
  have one : (1 : ℂ) ∈ alphabet G 0 := by
    exact mem_image.mpr ⟨fun _ => 1, mem_words.mpr (fun _ =>
      mem_image.mpr ⟨fun _ => 1,mem_words.mpr (fun _ => h1),by simp⟩),by simp⟩
  have ho : ∀ i, (1 : ℂ) ∈ alphabet G i := by
    intro i
    induction i with
    | zero => exact one
    | succ i ih => simpa using mix h0 h1 ih ih
  have hz : (0 : ℂ) ∈ alphabet G (j+1) := by simpa using mix h0 h0 (ho j) (ho j)
  have hs : ({0,1} : Finset ℂ) ⊆ alphabet G (j+1) := by
    intro v hv
    rcases mem_insert.mp hv with rfl|h
    · exact hz
    · rw [mem_singleton.mp h]; exact ho _
  simpa using card_le_card hs

end PlanarPatterns
end
end

/- Patterns.Growth -/
section
open Filter Finset Real
noncomputable section
namespace PlanarPatterns

/-- A fixed polynomial times a positive constant eventually lies below any geometric sequence. -/
theorem beats_poly {r C : ℝ} (hr : 1 < r) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, C * (j:ℝ)^k < r^j := by
  have hr' : 0 < r := by linarith
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/C by positivity))] with j hj
  rw [div_lt_div_iff₀ (by positivity) hc,one_mul,mul_comm] at hj
  exact hj

theorem log_alphabet (G : Finset ℂ) (j : ℕ) :
    log ((alphabet G j).card : ℝ) ≤ ((j:ℝ)+1)^(G.card+1) * log 2 := by
  by_cases h : (alphabet G j).card = 0
  · rw [h,Nat.cast_zero,log_zero]
    positivity
  have hs : ((alphabet G j).card : ℝ) ≤ (2^j+1 : ℝ)^((j+1)^G.card) := by
    exact_mod_cast alphabet_size G j
  have hi : (2:ℝ)^j + 1 ≤ 2^(j+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
  refine (log_le_log (by positivity) (hs.trans (pow_le_pow_left₀ (by positivity) hi _))).trans ?_
  rw [log_pow,log_pow]
  push_cast
  exact le_of_eq (by ring)

/-- A slow step of the alphabet sequence. The growth bound may count
many different words as the same complex value. -/
theorem slow_step (G : Finset ℂ) (h0 : (0 : ℂ) ∈ G) (h1 : (1 : ℂ) ∈ G)
    {r : ℝ} (hr : 1 < r) :
    ∃ j : ℕ, log ((alphabet G (j+2)).card : ℝ) ≤ r * log ((alphabet G (j+1)).card : ℝ) := by
  by_contra! h
  have hp : 0 < r := by linarith
  have hx (j : ℕ) : r^j * log 2 ≤ log ((alphabet G (j+1)).card : ℝ) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      apply log_le_log (by norm_num)
      exact_mod_cast alphabet_two G h0 h1 0
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (h j).le
  obtain ⟨j,hj,hj'⟩ := ((beats_poly hr (show 0 < (3:ℝ)^(G.card+1) by positivity) (G.card+1)).and
    (eventually_ge_atTop 1)).exists
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj'
  have hj2 : ((j:ℝ)+1+1)^(G.card+1) < r^j := by
    rw [← mul_pow] at hj
    exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (by linarith) _) hj
  have he := (hx j).trans (log_alphabet G (j+1))
  push_cast at he
  exact not_lt_of_ge he (mul_lt_mul_of_pos_right hj2 (log_pos (by norm_num)))

theorem alphabets (P : Finset ℂ) {r : ℝ} (hr : 1 < r) :
    ∃ A B : Finset ℂ, 2 ≤ A.card ∧ 2 ≤ B.card ∧ log B.card ≤ r * log A.card ∧
      ∀ h ∈ P, ∀ x ∈ A, ∀ y ∈ A, (1-h)*x + h*y ∈ B := by
  let G := insert (0 : ℂ) (insert 1 (P ∪ P.image (fun z => 1-z)))
  have h0 : (0:ℂ) ∈ G := mem_insert_self _ _
  have h1 : (1:ℂ) ∈ G := mem_insert_of_mem (mem_insert_self _ _)
  obtain ⟨j,hj⟩ := slow_step G h0 h1 hr
  refine ⟨alphabet G (j+1),alphabet G (j+2),alphabet_two G h0 h1 j,alphabet_two G h0 h1 (j+1),hj,?_⟩
  intro h hh x hx y hy
  exact mix (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _
    (mem_image_of_mem (fun z => 1-z) hh))))
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hh))) hx hy

end PlanarPatterns
end
end

/- Patterns.Finite -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

/-- A completely finite tradeoff, using the histogram of coordinate pairs. -/
theorem finite_bound {P A B : Finset ℂ} {m n : ℕ} (d : ℕ)
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (ha : 0 < A.card) (hclose : ∀ h ∈ P, ∀ x ∈ A, ∀ y ∈ A, (1-h)*x + h*y ∈ B)
    (hn : P.card * B.card^d ≤ n) :
    ∃ C, Realizes P m n C ∧ A.card^d * A.card^d ≤ (d+1)^(A.card*A.card)*C.card := by
  let X := words A d
  have hx : X.Nonempty := card_pos.mp (by rw [show X = words A d from rfl,card_words]; positivity)
  let J := A ×ˢ A
  let pair := fun (b : Pair (Fin d)) (i : Fin d) => (b.1 i,b.2 i)
  let hist := fun b => histogram J (pair b)
  obtain ⟨D,hd,he,hc⟩ := largest_class (X ×ˢ X) hist (hx.product hx)
  have hmem (b) (hb : b ∈ D) (i : Fin d) : pair b i ∈ J := by
    obtain ⟨hu,hv⟩ := mem_product.mp (hd hb)
    exact mem_product.mpr ⟨mem_words.mp hu i,mem_words.mp hv i⟩
  have hs (h : ℂ) (b) (hb : b ∈ D) :
      sq (lift b h).1 = ∑ a : J, (hist b a).val • Complex.normSq ((1-h)*a.val.1+h*a.val.2) := by
    exact (count_sum J (pair b) (hmem b hb)
      (fun a => Complex.normSq ((1-h)*a.1+h*a.2))).symm
  have hl : (cloud D P).card ≤ n := by
    have hsub : cloud D P ⊆ words B d ×ˢ P := by
      intro u hu
      obtain ⟨b,hb,h,hh,rfl⟩ := mem_cloud.mp hu
      refine mem_product.mpr ⟨mem_words.mpr (fun i => ?_),hh⟩
      obtain ⟨hu,hv⟩ := mem_product.mp (hmem b hb i)
      exact hclose h hh _ hu _ hv
    apply (card_le_card hsub).trans
    rw [card_product,card_words,mul_comm]
    exact hn
  obtain ⟨C,hr,hsize⟩ := realize_lift h0 h1 hm hp D (fun h _ b hb c hh => by
    rw [hs h b hb,hs h c hh,he b hb c hh]) hl
  refine ⟨C,hr,?_⟩
  have hi : ((X ×ˢ X).image hist).card ≤ (d+1)^(A.card*A.card) := by
    apply (card_le_univ _).trans
    simp [J,Fintype.card_fun]
  rw [card_product, show X = words A d from rfl, card_words] at hc
  rw [hsize]
  exact hc.trans (Nat.mul_le_mul_right _ hi)

end PlanarPatterns
end
end

/- Patterns.Scale -/
section
open Filter Real
noncomputable section
namespace PlanarPatterns

theorem scale {a b k : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 0 < k)
    {p : ℝ} (hp : 0 < p) (hr : p * log b < 2 * log a) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ d : ℕ, k*b^d ≤ n ∧
      (n:ℝ)^p * ((d:ℝ)+1)^q ≤ (a:ℝ)^d * (a:ℝ)^d := by
  have ha' : 0 < (a:ℝ) := by positivity
  have hb' : 0 < (b:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  let R := (a:ℝ)^2 / (b:ℝ)^p
  let C := ((k:ℝ)*b)^p
  have hR : 1 < R := by
    rw [show R = (a:ℝ)^2 / (b:ℝ)^p from rfl, one_lt_div (by positivity)]
    rw [← log_lt_log_iff (by positivity) (by positivity), log_rpow hb', log_pow]
    norm_num
    exact hr
  have hR0 : 0 < R := by linarith
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨D,hD⟩ := eventually_atTop.mp (beats_poly hR (mul_pos hc hR0) q)
  filter_upwards [eventually_ge_atTop (k*b^D)] with n hn
  have he : b^D ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])
  let d := Nat.log b (n/k)
  have hd : D ≤ d := Nat.le_log_of_pow_le hb he
  have hne : n/k ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) he)
  have htop : n < k*b^(d+1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hk]
    exact Nat.lt_pow_succ_log_self hb (n/k)
  refine ⟨d,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hk).mp (Nat.pow_log_le_self b hne)
  have haux := hD (d+1) (by omega)
  rw [pow_succ, mul_right_comm C R, Nat.cast_add, Nat.cast_one] at haux
  have hh := le_of_lt (lt_of_mul_lt_mul_right haux hR0.le)
  dsimp [R] at hh
  rw [div_pow, le_div_iff₀ (by positivity)] at hh
  have ht : (n:ℝ) ≤ (k:ℝ)*b^(d+1) := by exact_mod_cast htop.le
  have hpow : (n:ℝ)^p ≤ C * ((b:ℝ)^p)^d := by
    refine (rpow_le_rpow (by positivity) ht hp.le).trans_eq ?_
    rw [pow_succ',← mul_assoc,mul_rpow (by positivity) (by positivity),
      ← rpow_natCast (b:ℝ) d, ← rpow_mul hb'.le, mul_comm (d:ℝ), rpow_mul hb'.le, rpow_natCast]
  apply (mul_le_mul_of_nonneg_right hpow (by positivity)).trans
  rw [mul_right_comm C,← pow_mul,mul_comm 2,pow_mul,pow_two] at hh
  exact hh

theorem choose_alphabets (P : Finset ℂ) {p : ℝ} (hp : 0 < p) (hp' : p < 2) :
    ∃ A B : Finset ℂ, 2 ≤ A.card ∧ 2 ≤ B.card ∧ p * log B.card < 2 * log A.card ∧
      ∀ h ∈ P, ∀ x ∈ A, ∀ y ∈ A, (1-h)*x + h*y ∈ B := by
  let r := (p+2)/(2*p)
  have hr : 1 < r := by
    unfold r
    rw [lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨A,B,ha,hb,hle,hc⟩ := alphabets P hr
  refine ⟨A,B,ha,hb,?_,hc⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hp.le)
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (log_pos (by exact_mod_cast ha))
  unfold r
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

end PlanarPatterns
end
end

/- Patterns.Main -/
section
open Filter Finset
noncomputable section
namespace PlanarPatterns

/-- The fixed-cap theorem, for all sufficiently large integer sizes.
The family C counts unlabelled subsets sharing at most one point pairwise. The exponent can be any real below 2. -/
theorem fixed_cap {P : Finset ℂ} {m : ℕ} (hm : 3 ≤ m) (hsize : 2 ≤ P.card)
    (hc : Cap P m) {p : ℝ} (h : p < 2) :
    ∀ᶠ n : ℕ in atTop, ∃ C, Realizes P m n C ∧ (n:ℝ)^p ≤ (C.card:ℝ) := by
  obtain ⟨Q,h0,h1,hq,hd⟩ := normalize P hsize hc
  have hk : 0 < Q.card := card_pos.mpr ⟨0,h0⟩
  let r := max 1 p
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr' : r < 2 := max_lt (by norm_num) h
  obtain ⟨A,B,ha,hb,hc',hcl⟩ := choose_alphabets Q hr hr'
  filter_upwards [scale ha hb hk hr hc' (A.card*A.card), eventually_ge_atTop 1] with n hn hn'
  obtain ⟨d,hsize',hd'⟩ := hn
  obtain ⟨C,⟨X,hx,hcap,hthin,hs⟩,hcard⟩ :=
    finite_bound d h0 h1 hm hq (by omega) hcl hsize'
  refine ⟨C,⟨X,hx,hcap,hthin,fun R hR => ⟨(hs R hR).1,hd R (hs R hR).2⟩⟩,?_⟩
  have hu : (A.card:ℝ)^d * (A.card:ℝ)^d ≤ ((d:ℝ)+1)^(A.card*A.card) * C.card := by
    exact_mod_cast hcard
  apply (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (le_max_right (1:ℝ) p)).trans
  apply le_of_mul_le_mul_right _ (show 0 < ((d:ℝ)+1)^(A.card*A.card) by positivity)
  rw [mul_comm (C.card:ℝ)]
  exact hd'.trans hu

theorem conjecture_one (P : Finset ℂ) (m : ℕ) (hm : 3 ≤ m) (hs : 3 ≤ P.card)
    (hc : Cap P m) (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C, Realizes P m n C ∧ (n:ℝ)^(2-ε) ≤ (C.card:ℝ) :=
  eventually_atTop.mp (fixed_cap hm (by omega) hc (sub_lt_self _ he))

end PlanarPatterns
end
end

/- Patterns.Rate -/
section
open Filter Finset Real
noncomputable section
namespace PlanarPatterns

/-- The desired rate includes the intersection guarantee and every sufficiently
large integer size. The parameter t counts independent real parameters. -/
def Rate (P : Finset ℂ) (m t : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ C, Realizes P m n C ∧
    (n:ℝ)^2 * exp (-K * (log n)^(((t:ℝ)+1)/(t+2))) ≤ C.card

def budget (s c r j : ℕ) := 2^(s*(j+c)^(r+1))

theorem power_shift (c r : ℕ) : ∃ H : ℕ, ∀ j : ℕ, 1 ≤ j →
    (j+c)^(r+1) ≤ j^(r+1)+H*j^r := by
  induction r with
  | zero => exact ⟨c,fun j _ => by simp⟩
  | succ r ih =>
    obtain ⟨H,hH⟩ := ih
    refine ⟨c+H+H*c,fun j hj => ?_⟩
    rw [pow_succ (j+c) (r+1),pow_succ j (r+1)]
    apply (Nat.mul_le_mul_right (j+c) (hH j hj)).trans
    have h : H*c*j^r ≤ H*c*j^(r+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hj (Nat.le_succ _))
    rw [pow_succ] at h ⊢
    linarith only [h]

theorem budget_lower {s c r j : ℕ} (hs : 2 ≤ s) :
    j^(r+1) ≤ budget s c r j := by
  apply le_trans (Nat.pow_le_pow_left (Nat.le_add_right j c) (r+1))
  apply le_trans (Nat.le_mul_of_pos_left _ (show 0 < s by omega))
  exact (Nat.lt_two_pow_self).le

theorem choose_budget {s c r n : ℕ} (hs : 2 ≤ s) (hn : budget s c r 1 ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ budget s c r j ≤ n ∧ n < budget s c r (j+1) := by
  have h : ∃ j : ℕ, n < budget s c r (j+1) := by
    refine ⟨n,lt_of_lt_of_le ?_ (budget_lower hs)⟩
    have he := Nat.pow_le_pow_right (show 0 < n+1 by omega) (show 1 ≤ r+1 by omega)
    simpa using he
  let j := Nat.find h
  have hj : n < budget s c r (j+1) := Nat.find_spec h
  have hp : 1 ≤ j := Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hj; exact (not_lt_of_ge hn) hj)
  refine ⟨j,hp,le_of_not_gt (fun hf => ?_),hj⟩
  have hle : j ≤ j-1 := Nat.find_min' h (by rwa [Nat.sub_add_cancel hp])
  omega

theorem root_power {t j : ℕ} {y : ℝ} (hy : (j:ℝ)^(t+1+1) ≤ y) :
    (j:ℝ)^(t+1) ≤ y ^ (((t:ℝ)+1)/(t+2)) := by
  have h := rpow_le_rpow (by positivity) hy
    (show 0 ≤ ((t:ℝ)+1)/(t+2) by positivity)
  rw [← rpow_natCast_mul (by positivity),show (↑(t+1+1):ℝ)*((t+1)/(t+2)) = ↑(t+1) by
      push_cast; field_simp; ring, rpow_natCast] at h
  exact h

theorem log_budget {s c t j n : ℕ} (hs : 2 ≤ s) (hn : budget s c (t+1) j ≤ n) :
    (j:ℝ)^(t+1) ≤ (log n)^(((t:ℝ)+1)/(t+2)) := by
  have he : 1 ≤ 2*log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h : 2*j^(t+1+1) ≤ s*(j+c)^(t+1+1) :=
    Nat.mul_le_mul hs (Nat.pow_le_pow_left (Nat.le_add_right j c) _)
  have hh : (2:ℝ)*j^(t+1+1) ≤ ↑(s*(j+c)^(t+1+1)) := by exact_mod_cast h
  apply root_power
  apply le_trans _ (log_le_log (show (0:ℝ) < ↑(budget s c (t+1) j) by unfold budget; positivity)
    (show (budget s c (t+1) j:ℝ) ≤ n by exact_mod_cast hn))
  unfold budget
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (log_nonneg (by norm_num)))
  nlinarith only [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ (j:ℝ)^(t+1+1) by positivity)]

/-- A finite estimate at integral scales, with no asymptotic notation. -/
def Scales (P : Finset ℂ) (m t s c k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, budget s c (t+1) j ≤ n →
    ∃ C, Realizes P m n C ∧ 2^(2*s*j^(t+1+1)) ≤ 2^(k*j^(t+1))*C.card

theorem from_scales {P : Finset ℂ} {m t s c k : ℕ} (hs : 2 ≤ s)
    (h : Scales P m t s c k) : Rate P m t := by
  obtain ⟨H,hH⟩ := power_shift (1+c) (t+1)
  let D := 2*s*H+k+1
  have hd : 0 < D := by unfold D; omega
  have ht : 0 < log 2 := log_pos (by norm_num)
  refine ⟨D*log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (budget s c (t+1) 1)] with n hn
  obtain ⟨j,hj,hlo,hhi⟩ := choose_budget hs hn
  obtain ⟨C,hC,hu⟩ := h j hj n hlo
  have hi : n^2 ≤ 2^(D*j^(t+1))*C.card := by
    apply (Nat.pow_le_pow_left hhi.le 2).trans
    unfold budget
    rw [← pow_mul]
    have ha : s*(j+1+c)^(t+1+1)*2 ≤ 2*s*H*j^(t+1)+2*s*j^(t+1+1) := by
      rw [add_assoc j]
      linarith only [Nat.mul_le_mul_left (2*s) (hH j hj)]
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans
    rw [pow_add]
    apply (Nat.mul_le_mul_left _ hu).trans
    rw [← mul_assoc,← pow_add]
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold D
    rw [add_mul,add_mul]
    omega
  refine ⟨C,hC,?_⟩
  have hcast : (n:ℝ)^2 ≤ (2:ℝ)^(D*j^(t+1))*C.card := by exact_mod_cast hi
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (C.card:ℝ)]
  apply hcast.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← exp_log (show 0 < (2:ℝ)^(D*j^(t+1)) by positivity), log_pow,exp_le_exp]
  push_cast
  rw [mul_right_comm (D:ℝ)]
  exact mul_le_mul_of_nonneg_left (log_budget hs hlo) (by positivity)

end PlanarPatterns
end
end

/- Patterns.Boxes -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

def Four (G : Finset ℝ) := G ×ˢ G ×ˢ G ×ˢ G

/-- A uniform class chosen by the four real Gram entries. -/
theorem gram_finite {P A B : Finset ℂ} {G : Finset ℝ} {m n : ℕ} (d : ℕ)
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (ha : 0 < A.card) (hclose : ∀ h ∈ P, ∀ x ∈ A, ∀ y ∈ A, (1-h)*x+h*y ∈ B)
    (hg : ∀ x ∈ words A d, ∀ y ∈ words A d, gram (x,y) ∈ Four G)
    (hn : P.card * B.card^d ≤ n) :
    ∃ C, Realizes P m n C ∧ A.card^d * A.card^d ≤ G.card^4*C.card := by
  let X := words A d
  have hx : X.Nonempty := card_pos.mp (by rw [show X = words A d from rfl,card_words]; positivity)
  obtain ⟨D,hd,he,hc⟩ := largest_class (X ×ˢ X) gram (hx.product hx)
  have hl : (cloud D P).card ≤ n := by
    have hsub : cloud D P ⊆ words B d ×ˢ P := by
      intro u hu
      obtain ⟨b,hb,h,hh,rfl⟩ := mem_cloud.mp hu
      refine mem_product.mpr ⟨mem_words.mpr (fun i => ?_),hh⟩
      obtain ⟨hu,hv⟩ := mem_product.mp (hd hb)
      exact hclose h hh _ (mem_words.mp hu i) _ (mem_words.mp hv i)
    apply (card_le_card hsub).trans
    rw [card_product,card_words,mul_comm]
    exact hn
  obtain ⟨C,hr,hsize⟩ := realize_lift h0 h1 hm hp D (fun h _ b hb c hh => by
    rw [gram_identity,gram_identity,he b hb c hh]) hl
  refine ⟨C,hr,?_⟩
  have hi : ((X ×ˢ X).image gram).card ≤ G.card^4 := by
    have hs : (X ×ˢ X).image gram ⊆ Four G := by
      intro u hu
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hu
      exact hg x (mem_product.mp hxy).1 y (mem_product.mp hxy).2
    apply (card_le_card hs).trans
    simp only [Four,card_product]
    exact le_of_eq (by ring)
  rw [card_product,show X = words A d from rfl,card_words] at hc
  rw [hsize]
  exact hc.trans (Nat.mul_le_mul_right _ hi)

/-- The input to the quantitative construction concerns just the one-coordinate
alphabets and the range of four real sums. No assertion about planar copies
or about asymptotic behavior is assumed. -/
def Boxes (P : Finset ℂ) (t s c k : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ A B : Finset ℂ, ∃ G : Finset ℝ,
    2^(s*j^(t+1)) ≤ A.card ∧ B.card ≤ 2^(s*(j+c)^(t+1)) ∧
    G.card ≤ 2^(k*j^(t+1)) ∧
    (∀ h ∈ P, ∀ x ∈ A, ∀ y ∈ A, (1-h)*x+h*y ∈ B) ∧
    (∀ x ∈ words A j, ∀ y ∈ words A j, gram (x,y) ∈ Four G)

theorem box_scales {P : Finset ℂ} {m t s c k : ℕ} (hs : 2 ≤ s)
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (hb : Boxes P t s c k) : Scales P m t s (c+P.card) (4*k) := by
  intro j hj n hn
  obtain ⟨A,B,G,ha,hu,hg,hl,hh⟩ := hb j hj
  have hsize : P.card * B.card^j ≤ n := by
    apply le_trans _ hn
    apply (Nat.mul_le_mul (Nat.lt_two_pow_self (n := P.card)).le (Nat.pow_le_pow_left hu j)).trans
    unfold budget
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    let r := j+(c+P.card)
    have hi : 1 ≤ s*r^(t+1) := Nat.mul_pos (by omega) (pow_pos (by unfold r; omega) _)
    have hr : P.card ≤ s*r^(t+1)*(c+P.card) :=
      le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hi)
    have hm' := Nat.mul_le_mul_right j (Nat.mul_le_mul_left s
      (Nat.pow_le_pow_left (show j+c ≤ r by unfold r; omega) (t+1)))
    change _ ≤ s*r^(t+1+1)
    rw [pow_succ r (t+1), ← mul_assoc]
    exact (Nat.add_le_add hr hm').trans (le_of_eq (by unfold r;ring))
  obtain ⟨C,hC,hc⟩ := gram_finite j h0 h1 hm hp
    (lt_of_lt_of_le (by positivity) ha) hl hh hsize
  refine ⟨C,hC,?_⟩
  have hi := Nat.pow_le_pow_left ha j
  have hg' := Nat.pow_le_pow_left hg 4
  rw [← pow_mul,show k*j^(t+1)*4=4*k*j^(t+1) by ring] at hg'
  apply le_trans _ (le_trans hc (Nat.mul_le_mul_right _ hg'))
  rw [← pow_mul] at hi
  rw [pow_succ j (t+1),show 2*s*(j^(t+1)*j)=s*j^(t+1)*j+s*j^(t+1)*j by ring,pow_add]
  exact Nat.mul_le_mul hi hi

theorem from_boxes {P : Finset ℂ} {m t s c k : ℕ} (hs : 2 ≤ s)
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (hb : Boxes P t s c k) : Rate P m t :=
  from_scales hs (box_scales hs h0 h1 hm hp hb)

end PlanarPatterns
end
end

/- Patterns.Arithmetic -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

/-- A filtered family of coefficient boxes in the reals. The size convention
is degree strictly below L in each of t independent variables, with s
basis elements. D clears the finitely many fixed denominators. -/
structure Arithmetic (P : Finset ℂ) (t s b H : ℕ) (D : ℝ)
    (I : ℕ → ℕ → Finset ℝ) : Prop where
  nz : D ≠ 0
  dim : 1 ≤ s
  card : ∀ L M, (I L M).card = (2*M+1)^(s*L^t)
  neg : ∀ {L M x}, x ∈ I L M → -x ∈ I L M
  add : ∀ {L M N x y}, x ∈ I L M → y ∈ I L N → x+y ∈ I L (M+N)
  sum : ∀ {L M d} (f : Fin d → ℝ), (∀ i, f i ∈ I L M) → ∑ i, f i ∈ I L (d*M)
  prod : ∀ {L M x y}, x ∈ I L M → y ∈ I L M →
    D*(x*y) ∈ I (2*L+b) (H*L^t*M^2)
  action : ∀ h ∈ P, ∀ {L M x}, x ∈ I L M →
    D*((1-h).re*x) ∈ I (L+b) (H*M) ∧ D*((1-h).im*x) ∈ I (L+b) (H*M) ∧
    D*(h.re*x) ∈ I (L+b) (H*M) ∧ D*(h.im*x) ∈ I (L+b) (H*M)

def plane (A : Finset ℝ) : Finset ℂ :=
  (A ×ˢ A).image (fun p => Complex.mk p.1 p.2)

theorem plane_mem {A : Finset ℝ} {x : ℂ} : x ∈ plane A ↔ x.re ∈ A ∧ x.im ∈ A := by
  constructor
  · intro hx
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
    exact mem_product.mp h
  · intro hx
    exact mem_image.mpr ⟨(x.re,x.im),mem_product.mpr hx,rfl⟩

theorem plane_card (A : Finset ℝ) : (plane A).card = A.card^2 := by
  unfold plane
  rw [card_image_of_injective,card_product,pow_two]
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  simp at h
  exact Prod.ext h.1 h.2

def unscale (D : ℝ) (A : Finset ℝ) : Finset ℝ := A.image (fun x => x/D)

theorem unscale_mem {D x : ℝ} {A : Finset ℝ} (hd : D ≠ 0) (h : D*x ∈ A) :
    x ∈ unscale D A := mem_image.mpr ⟨D*x,h,mul_div_cancel_left₀ _ hd⟩

variable {P : Finset ℂ} {t s b H : ℕ} {D : ℝ} {I : ℕ → ℕ → Finset ℝ}

theorem Arithmetic.closed (ha : Arithmetic P t s b H D I)
    {L M : ℕ} (h : ℂ) (hh : h ∈ P) (x : ℂ) (hx : x ∈ plane (I L M))
    (y : ℂ) (hy : y ∈ plane (I L M)) :
    (1-h)*x+h*y ∈ plane (unscale D (I (L+b) (4*H*M))) := by
  obtain ⟨xr,xi⟩ := plane_mem.mp hx
  obtain ⟨yr,yi⟩ := plane_mem.mp hy
  obtain ⟨r1,r2,_,_⟩ := ha.action h hh xr
  obtain ⟨i1,i2,_,_⟩ := ha.action h hh xi
  obtain ⟨_,_,r3,r4⟩ := ha.action h hh yr
  obtain ⟨_,_,i3,i4⟩ := ha.action h hh yi
  rw [show 4*H*M=H*M+H*M+(H*M+H*M) by ring]
  apply plane_mem.mpr
  constructor
  · apply unscale_mem ha.nz
    rw [Complex.add_re,Complex.mul_re,Complex.mul_re,mul_add,mul_sub,mul_sub,
      sub_eq_add_neg,sub_eq_add_neg]
    exact ha.add (ha.add r1 (ha.neg i2)) (ha.add r3 (ha.neg i4))
  · apply unscale_mem ha.nz
    rw [Complex.add_im,Complex.mul_im,Complex.mul_im,mul_add,mul_add,mul_add]
    exact ha.add (ha.add i1 r2) (ha.add i3 r4)

theorem Arithmetic.grams (ha : Arithmetic P t s b H D I)
    {L M d : ℕ} (x : Fin d → ℂ) (hx : x ∈ words (plane (I L M)) d)
    (y : Fin d → ℂ) (hy : y ∈ words (plane (I L M)) d) :
    gram (x,y) ∈ Four (unscale D (I (2*L+b) (2*d*H*L^t*M^2))) := by
  let K := H*L^t*M^2
  rw [show 2*d*H*L^t*M^2=d*(K+K) by unfold K;ring]
  have hu (f : Fin d → ℝ) (hf : ∀ i, D*f i ∈ I (2*L+b) (K+K)) :
      ∑ i, f i ∈ unscale D (I (2*L+b) (d*(K+K))) := by
    apply unscale_mem ha.nz
    rw [mul_sum]
    exact ha.sum _ hf
  have hs (z : Fin d → ℂ) (hz : z ∈ words (plane (I L M)) d) :
      sq z ∈ unscale D (I (2*L+b) (d*(K+K))) := by
    apply hu
    intro i
    obtain ⟨u,v⟩ := plane_mem.mp (mem_words.mp hz i)
    rw [Complex.normSq_apply,mul_add]
    exact ha.add (ha.prod u u) (ha.prod v v)
  refine mem_product.mpr ⟨hs x hx,mem_product.mpr ⟨hs y hy,mem_product.mpr ⟨?_,?_⟩⟩⟩
  · apply hu
    intro i
    obtain ⟨u,v⟩ := plane_mem.mp (mem_words.mp hx i)
    obtain ⟨w,z⟩ := plane_mem.mp (mem_words.mp hy i)
    rw [mul_add]
    exact ha.add (ha.prod u w) (ha.prod v z)
  · apply hu
    intro i
    obtain ⟨u,v⟩ := plane_mem.mp (mem_words.mp hx i)
    obtain ⟨w,z⟩ := plane_mem.mp (mem_words.mp hy i)
    rw [mul_sub,sub_eq_add_neg]
    exact ha.add (ha.prod u z) (ha.neg (ha.prod v w))

end PlanarPatterns
end
end

/- Patterns.Counting -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem gram_size {j : ℕ} (t s b H : ℕ) (hj : 1 ≤ j) :
    (2*(2*j*H*j^t*(2^j)^2)+1)^(s*(2*j+b)^t) ≤
    2^(((4*H+1+1+t+2)*s*(2+b)^t)*j^(t+1)) := by
  have h2 : j ≤ 2^j := Nat.lt_two_pow_self.le
  have ha : 2*(2*j*H*j^t*(2^j)^2)+1 ≤ 2^((4*H+1+1+t+2)*j) := by
    have hh : (4*H+1) ≤ 2^((4*H+1)*j) :=
      le_trans (Nat.le_mul_of_pos_right _ hj) Nat.lt_two_pow_self.le
    have hp : 1 ≤ j*j^t*(2^j)^2 := by apply Nat.succ_le_of_lt; positivity
    apply le_trans (b := (4*H+1)*j*j^t*(2^j)^2) (by linarith only [hp])
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hh h2)
      (Nat.pow_le_pow_left h2 t)) (Nat.le_refl ((2^j)^2)))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    exact le_of_eq (by congr 1;ring)
  have hb : 2*j+b ≤ (2+b)*j := by nlinarith
  apply le_trans (Nat.pow_le_pow_left ha _)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s (Nat.pow_le_pow_left hb t)))
  exact le_of_eq (by rw [mul_pow,pow_succ];ring)

theorem Arithmetic.boxes {P : Finset ℂ} {t s b H : ℕ} {D : ℝ} {I : ℕ → ℕ → Finset ℝ}
    (ha : Arithmetic P t s b H D I) :
    Boxes P t (2*s) (b+8*H+1) ((4*H+1+1+t+2)*s*(2+b)^t) := by
  intro j hj
  let M := 2^j
  refine ⟨plane (I j M),plane (unscale D (I (j+b) (4*H*M))),
    unscale D (I (2*j+b) (2*j*H*j^t*M^2)),?_,?_,?_,ha.closed,ha.grams⟩
  · rw [plane_card,ha.card]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (show 2^j ≤ 2*M+1 by unfold M;omega)
      (s*j^t)) 2)
    rw [← pow_mul,← pow_mul,pow_succ j t]
    exact le_of_eq (by congr 1;ring)
  · rw [plane_card]
    apply le_trans (Nat.pow_le_pow_left card_image_le 2)
    rw [ha.card]
    have hi : 2*(4*H*M)+1 ≤ 2^(j+(b+8*H+1)) := by
      have h : 8*H+1 ≤ 2^(b+8*H+1) :=
        le_trans (by omega : 8*H+1 ≤ b+8*H+1) Nat.lt_two_pow_self.le
      have hp : 1 ≤ 2^j := by apply Nat.succ_le_of_lt; positivity
      rw [pow_add]
      unfold M
      linarith only [hp,Nat.mul_le_mul_left (2^j) h]
    apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hi _) 2)
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left s
      (Nat.pow_le_pow_left (show j+b ≤ j+(b+8*H+1) by omega) t))))
    exact le_of_eq (by rw [pow_succ (j+(b+8*H+1)) t];ring)
  · apply le_trans card_image_le
    rw [ha.card]
    exact gram_size t s b H hj

theorem arithmetic_rate {P : Finset ℂ} {m t s b H : ℕ} {D : ℝ} {I : ℕ → ℕ → Finset ℝ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (ha : Arithmetic P t s b H D I) : Rate P m t :=
  from_boxes (by have := ha.dim; omega) h0 h1 hm hp ha.boxes

end PlanarPatterns
end
end

/- Patterns.Lattice -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

variable {s : ℕ} (v : Fin s → ℝ)

def lin (a : Fin s → ℤ) : ℝ := ∑ i, (a i : ℝ)*v i
def lattice (M : ℕ) : Finset ℝ :=
  (words (Icc (-(M:ℤ)) (M:ℤ)) s).image (lin v)

theorem in_lattice {M : ℕ} {x : ℝ} :
    x ∈ lattice v M ↔ ∃ a : Fin s → ℤ, (∀ i, |a i| ≤ (M:ℤ)) ∧ lin v a = x := by
  simp only [lattice,mem_image,mem_words,mem_Icc,abs_le]

theorem lattice_card (hv : Function.Injective (lin v)) (M : ℕ) :
    (lattice v M).card = (2*M+1)^s := by
  unfold lattice
  rw [card_image_of_injective _ hv,card_words,Int.card_Icc]
  congr 1
  omega

theorem lattice_neg {x : ℝ} {M : ℕ} (hx : x ∈ lattice v M) : -x ∈ lattice v M := by
  obtain ⟨a,ha,rfl⟩ := (in_lattice v).mp hx
  exact (in_lattice v).mpr ⟨fun i => -a i,fun i => by simpa using ha i,
    by simp [lin,sum_neg_distrib]⟩

theorem lattice_add {x y : ℝ} {M N : ℕ} (hx : x ∈ lattice v M) (hy : y ∈ lattice v N) :
    x+y ∈ lattice v (M+N) := by
  obtain ⟨a,ha,rfl⟩ := (in_lattice v).mp hx
  obtain ⟨b,hb,rfl⟩ := (in_lattice v).mp hy
  refine (in_lattice v).mpr ⟨fun i => a i+b i,fun i => ?_,by simp [lin,add_mul,sum_add_distrib]⟩
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (ha i) (hb i))

theorem lattice_sum {M d : ℕ} (f : Fin d → ℝ) (hf : ∀ i, f i ∈ lattice v M) :
    ∑ i, f i ∈ lattice v (d*M) := by
  choose a ha he using fun i => (in_lattice v).mp (hf i)
  refine (in_lattice v).mpr ⟨fun j => ∑ i, a i j,fun j => ?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (fun i _ => ha i j)).trans (by simp)
  · simp only [lin,Int.cast_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => he i)

theorem lattice_mul {M N : ℕ} {x : ℝ} {a : ℤ} (hx : x ∈ lattice v M) (ha : |a| ≤ (N:ℤ)) :
    (a:ℝ)*x ∈ lattice v (N*M) := by
  obtain ⟨b,hb,rfl⟩ := (in_lattice v).mp hx
  refine (in_lattice v).mpr ⟨fun i => a*b i,fun i => ?_,by simp [lin,mul_sum,mul_assoc]⟩
  rw [abs_mul,Nat.cast_mul]
  exact mul_le_mul ha (hb i) (abs_nonneg _) (by positivity)

theorem lattice_mono {M N : ℕ} (h : M ≤ N) : lattice v M ⊆ lattice v N := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (in_lattice v).mp hx
  exact (in_lattice v).mpr ⟨a,fun i => (ha i).trans (by exact_mod_cast h),rfl⟩

theorem lattice_action {M R : ℕ} {w x : ℝ} (hw : ∀ i, w*v i ∈ lattice v R)
    (hx : x ∈ lattice v M) : w*x ∈ lattice v (s*(M*R)) := by
  obtain ⟨a,ha,rfl⟩ := (in_lattice v).mp hx
  unfold lin
  rw [mul_sum]
  apply lattice_sum
  intro i
  rw [mul_left_comm]
  exact lattice_mul v (hw i) (ha i)

theorem lattice_product {D x y : ℝ} {R M : ℕ}
    (ht : ∀ i j, D*(v i*v j) ∈ lattice v R)
    (hx : x ∈ lattice v M) (hy : y ∈ lattice v M) :
    D*(x*y) ∈ lattice v (s*s*R*M^2) := by
  have he (i) : D*y*v i ∈ lattice v (s*(M*R)) := by
    rw [mul_right_comm]
    apply lattice_action v _ hy
    intro j
    rw [mul_assoc]
    exact ht i j
  rw [show D*(x*y) = D*y*x by ring,show s*s*R*M^2=s*(M*(s*(M*R))) by ring]
  exact lattice_action v he hx

end PlanarPatterns
end
end

/- Patterns.Field -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem clear_rat (T : Finset ℚ) : ∃ D : ℝ, D ≠ 0 ∧ ∃ R : ℕ,
    ∀ q ∈ T, ∃ n : ℤ, |n| ≤ (R:ℤ) ∧ (n:ℝ) = D*(q:ℝ) := by
  let D := ∏ q ∈ T, q.den
  have hd : 0 < D := prod_pos (fun q _ => q.den_pos)
  have hi (q : T) : ∃ n : ℤ, (n:ℝ) = (D:ℝ)*(q.val:ℝ) := by
    obtain ⟨m,hm⟩ := dvd_prod_of_mem Rat.den q.property
    refine ⟨(m:ℤ)*q.val.num,?_⟩
    change D = _ at hm
    have : (q.val.den:ℝ) ≠ 0 := by exact_mod_cast q.val.den_nz
    rw [hm,Rat.cast_def]
    push_cast
    field_simp
    ring
  choose a ha using hi
  refine ⟨D,by positivity,univ.sup (fun q => (a q).natAbs),fun q hq => ?_⟩
  let x : T := ⟨q,hq⟩
  have h := le_sup (f := fun q => (a q).natAbs) (mem_univ x)
  refine ⟨a x,?_,ha x⟩
  change (a x).natAbs ≤ _ at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

variable {K : IntermediateField ℚ ℝ} {s : ℕ}

theorem lin_inj (e : Basis (Fin s) ℚ K) :
    Function.Injective (lin (fun i => (e i : ℝ))) := by
  have he (a : Fin s → ℤ) :
      ((e.equivFun.symm (fun i => (a i:ℚ)) : K):ℝ) = lin (fun i => (e i : ℝ)) a := by
    rw [Basis.equivFun_symm_apply,IntermediateField.coe_sum]
    simp only [lin,IntermediateField.coe_smul]
    simp only [Rat.smul_def,Rat.cast_intCast]
  intro a b hab
  rw [← he,← he] at hab
  have hh := e.equivFun.symm.injective (Subtype.ext hab)
  funext i
  have hi := congrFun hh i
  exact_mod_cast hi

theorem field_clear (e : Basis (Fin s) ℚ K) (T : Finset ℝ) (ht : ∀ z ∈ T, z ∈ K) :
    ∃ D : ℝ, D ≠ 0 ∧ ∃ R : ℕ, ∀ z ∈ T, D*z ∈ lattice (fun i => (e i : ℝ)) R := by
  let a := fun z : T => e.repr ⟨z.val,ht _ z.property⟩
  let Q := univ.biUnion fun z : T => univ.image (fun i => a z i)
  obtain ⟨D,hd,R,hr⟩ := clear_rat Q
  refine ⟨D,hd,R,fun z hz => ?_⟩
  let x : T := ⟨z,hz⟩
  have hq (i) : a x i ∈ Q :=
    mem_biUnion.mpr ⟨x,mem_univ x,mem_image_of_mem (fun k => a x k) (mem_univ i)⟩
  choose w hw he using fun i => hr _ (hq i)
  refine (in_lattice _).mpr ⟨w,hw,?_⟩
  have hb : ∑ i, (a x i : ℝ)*(e i:ℝ) = z := by
    have h := congrArg (fun u : K => (u:ℝ)) (e.sum_repr ⟨z,ht _ hz⟩)
    simp only [IntermediateField.coe_sum,IntermediateField.coe_smul,Rat.smul_def] at h
    exact h
  unfold lin
  simp only [he,mul_assoc,← mul_sum,hb]

end PlanarPatterns
end
end

/- Patterns.Algebraic -/
section
open Finset Filter
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem number_field_rate {P : Finset ℂ} {m : ℕ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]
    (hk : ∀ h ∈ P, h.re ∈ K ∧ h.im ∈ K) : Rate P m 0 := by
  let s := Module.finrank ℚ K
  let e := Module.finBasis ℚ K
  let v := fun i : Fin s => (e i : ℝ)
  have hs : 1 ≤ s := Module.finrank_pos
  let A := fun h : ℂ => ({(1-h).re,(1-h).im,h.re,h.im} : Finset ℝ)
  let U := univ.image v ∪ P.biUnion A
  let T := (U ×ˢ univ.image v).image (fun p => p.1*p.2)
  have hv (x) (hx : x ∈ univ.image v) : x ∈ K := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  have hu (x) (hx : x ∈ U) : x ∈ K := by
    rcases mem_union.mp hx with h|h
    · exact hv x h
    obtain ⟨h,hh,ha⟩ := mem_biUnion.mp h
    obtain ⟨hr,hi⟩ := hk h hh
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · simpa using K.sub_mem K.one_mem hr
    · simpa using K.neg_mem hi
    · exact hr
    · exact hi
  have ht (z) (hz : z ∈ T) : z ∈ K := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
    exact K.mul_mem (hu _ (mem_product.mp h).1) (hv _ (mem_product.mp h).2)
  obtain ⟨D,hd,R,hr⟩ := field_clear e T ht
  have hh (x) (hx : x ∈ U) (i) : D*(x*v i) ∈ lattice v R :=
    hr _ (mem_image.mpr ⟨(x,v i),mem_product.mpr ⟨hx,mem_image_of_mem v (mem_univ i)⟩,rfl⟩)
  have ha : Arithmetic P 0 s 0 (s*s*R) D (fun _ => lattice v) := by
    refine ⟨hd,hs,fun L M => by simpa using lattice_card v (lin_inj e) M,
      fun {_ _ _} => lattice_neg v,fun {_ _ _ _ _} => lattice_add v,
      fun {_ _ _} => lattice_sum v,?_,?_⟩
    · intro L M x y hx hy
      simp only [pow_zero,mul_one]
      exact lattice_product v (fun i => hh _ (mem_union_left _ (mem_image_of_mem v (mem_univ i)))) hx hy
    · intro h hP L M x hx
      have aux (w) (hw : w ∈ A h) : D*(w*x) ∈ lattice v (s*s*R*M) := by
        rw [← mul_assoc]
        have hi : s*(M*R) ≤ s*s*R*M := by
          have hle : s ≤ s*s := Nat.le_mul_of_pos_right _ hs
          linarith only [Nat.mul_le_mul_right (M*R) hle]
        apply lattice_mono v hi
        apply lattice_action v _ hx
        intro i
        rw [mul_assoc]
        exact hh w (mem_union_right _ (mem_biUnion.mpr ⟨h,hP,hw⟩)) i
      exact ⟨aux _ (by simp [A]),aux _ (by simp [A]),aux _ (by simp [A]),aux _ (by simp [A])⟩
  exact arithmetic_rate h0 h1 hm hp ha

/-- The quantitative square-root logarithmic loss for all normalized
patterns with algebraic real and imaginary coordinates. -/
theorem algebraic_rate {P : Finset ℂ} {m : ℕ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (halg : ∀ h ∈ P, IsAlgebraic ℚ h.re ∧ IsAlgebraic ℚ h.im) : Rate P m 0 := by
  let T := P.image Complex.re ∪ P.image Complex.im
  let K := IntermediateField.adjoin ℚ (T : Set ℝ)
  have hi : ∀ x ∈ (T : Set ℝ), IsIntegral ℚ x := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (halg z hz).1.isIntegral
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (halg z hz).2.isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hi
  apply number_field_rate h0 h1 hm hp K
  intro h hh
  exact ⟨IntermediateField.subset_adjoin ℚ (T : Set ℝ)
    (mem_union_left _ (mem_image_of_mem _ hh)),IntermediateField.subset_adjoin ℚ (T : Set ℝ)
    (mem_union_right _ (mem_image_of_mem _ hh))⟩

theorem rate_preimage {P Q : Finset ℂ} {m t : ℕ} (h : ∀ R, Direct Q R → Direct P R)
    (hr : Rate Q m t) : Rate P m t := by
  obtain ⟨K,hK,hq⟩ := hr
  refine ⟨K,hK,?_⟩
  filter_upwards [hq] with n hn
  obtain ⟨C,⟨X,hx,hcap,hthin,hs⟩,hcard⟩ := hn
  exact ⟨C,⟨X,hx,hcap,hthin,fun R hR => ⟨(hs R hR).1,h R (hs R hR).2⟩⟩,hcard⟩

end PlanarPatterns
end
end

/- Patterns.Collect -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

/-- All integer coefficient vectors on a finite basis. -/
def coordSum {α : Type} [Fintype α] (f : α → ℝ) (a : α → ℤ) :=
  ∑ i, (a i : ℝ)*f i

def spanBox {α : Type} [Fintype α] (f : α → ℝ) (M : ℕ) : Finset ℝ :=
  (univ : Finset (α → Icc (-(M:ℤ)) (M:ℤ))).image
    (fun a => coordSum f (fun i => (a i).val))

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {f : α → ℝ}
    {x y : ℝ} {M N : ℕ}

theorem span_mem : x ∈ spanBox f M ↔ ∃ a : α → ℤ, (∀ i, |a i| ≤ (M:ℤ)) ∧ coordSum f a = x := by
  constructor
  · intro hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact ⟨_,fun i => abs_le.mpr (mem_Icc.mp (a i).property),rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact mem_image.mpr ⟨fun i => ⟨a i,mem_Icc.mpr (abs_le.mp (ha i))⟩,mem_univ _,rfl⟩

theorem span_card (hf : Function.Injective (coordSum f)) (M : ℕ) :
    (spanBox f M).card = (2*M+1)^Fintype.card α := by
  unfold spanBox
  rw [card_image_of_injective,card_univ,Fintype.card_fun,Fintype.card_coe,Int.card_Icc]
  · congr 1
    omega
  · intro a b hab
    exact funext fun i => Subtype.ext (congrFun (hf hab) i)

theorem span_neg (hx : x ∈ spanBox f M) : -x ∈ spanBox f M := by
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hx
  exact span_mem.mpr ⟨fun i => -a i,fun i => by simpa using ha i,
    by simp [coordSum,sum_neg_distrib]⟩

theorem span_add (hx : x ∈ spanBox f M) (hy : y ∈ spanBox f N) :
    x+y ∈ spanBox f (M+N) := by
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hx
  obtain ⟨b,hb,rfl⟩ := span_mem.mp hy
  refine span_mem.mpr ⟨fun i => a i+b i,fun i => ?_,by simp [coordSum,add_mul,sum_add_distrib]⟩
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (ha i) (hb i))

theorem span_sum {d : ℕ} (g : Fin d → ℝ) (hg : ∀ i, g i ∈ spanBox f M) :
    ∑ i, g i ∈ spanBox f (d*M) := by
  choose a ha he using fun i => span_mem.mp (hg i)
  refine span_mem.mpr ⟨fun j => ∑ i, a i j,fun j => ?_,?_⟩
  · apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum (fun i _ => ha i j)).trans (by simp)
  · simp only [coordSum,Int.cast_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => he i)

/-- Collect coefficients by output index. A key recovers the summand
given its output index, bounding the number of terms per coefficient. -/
theorem collect (f : α → ℝ) (g : β → α) (key : β → γ) (a : β → ℤ)
    (hinj : ∀ i j, g i = g j → key i = key j → i = j)
    (ha : ∀ i, |a i| ≤ (M:ℤ)) (hn : Fintype.card γ*M ≤ N) :
    ∑ i, (a i:ℝ)*f (g i) ∈ spanBox f N := by
  let B := fun x => univ.filter (fun i => g i = x)
  refine span_mem.mpr ⟨fun x => ∑ i ∈ B x, a i,fun x => ?_,?_⟩
  · have h : (B x).card ≤ Fintype.card γ := by
      apply le_trans (le_of_eq _) (card_le_univ ((B x).image key))
      symm
      apply card_image_iff.mpr
      intro i hi j hj he
      exact hinj i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun i _ => ha i)).trans
    rw [sum_const,nsmul_eq_mul]
    exact_mod_cast (Nat.mul_le_mul_right M h).trans hn
  · unfold coordSum
    simp only [Int.cast_sum,sum_mul]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g)
      (fun i _ => mem_univ _) (fun i => (a i:ℝ)*f (g i))]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]

end PlanarPatterns
end
end

/- Patterns.Monomials -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical
abbrev Degrees (t L : ℕ) := ↥(words (range L) t)
abbrev Slot (s t L : ℕ) := Fin s × Degrees t L

variable {s t L b : ℕ}

theorem card_slot (s t L : ℕ) : Fintype.card (Slot s t L) = s*L^t := by
  simp only [Slot,Degrees,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_words,card_range]

def joinDeg (u : Degrees t L) (v : Degrees t b) : Degrees t (L+b) :=
  ⟨fun i => u.val i+v.val i,mem_words.mpr fun i => mem_range.mpr
    (Nat.add_lt_add (mem_range.mp (mem_words.mp u.property i))
      (mem_range.mp (mem_words.mp v.property i)))⟩

theorem join_cancel {u v : Degrees t L} {w : Degrees t b} (h : joinDeg u w = joinDeg v w) :
    u = v := Subtype.ext (funext fun i => Nat.add_right_cancel (congrFun
      (congrArg (fun z : Degrees t (L+b) => z.val) h) i))

theorem join_cancel' {u v : Degrees t L} {w : Degrees t b} (h : joinDeg w u = joinDeg w v) :
    u = v := Subtype.ext (funext fun i => Nat.add_left_cancel (congrFun
      (congrArg (fun z : Degrees t (b+L) => z.val) h) i))

def monoVal (z : Fin t → ℝ) (u : Degrees t L) := ∏ i, z i ^ u.val i

theorem mono_mul (z : Fin t → ℝ) (u : Degrees t L) (v : Degrees t b) :
    monoVal z (joinDeg u v) = monoVal z u * monoVal z v := by
  simp [monoVal,joinDeg,pow_add,prod_mul_distrib]

def coeff (e : Fin s → ℝ) (z : Fin t → ℝ) (L : ℕ) (u : Slot s t L) :=
  e u.1 * monoVal z u.2

def seriesBox (e : Fin s → ℝ) (z : Fin t → ℝ) (L M : ℕ) := spanBox (coeff e z L) M

variable {e : Fin s → ℝ} {z : Fin t → ℝ} {x y D : ℝ} {R M : ℕ}

theorem coeff_action (w : ℝ) (h : ∀ i, D*(w*e i) ∈ seriesBox e z b R)
    (hx : x ∈ seriesBox e z L M) :
    D*(w*x) ∈ seriesBox e z (L+b) ((s*(s*b^t)*R)*M) := by
  choose c hc he using fun i => span_mem.mp (h i)
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hx
  let g : Slot s t L × Slot s t b → Slot s t (L+b) :=
    fun p => (p.2.1,joinDeg p.1.2 p.2.2)
  let key := fun p : Slot s t L × Slot s t b => (p.1.1,p.2)
  let f := fun p : Slot s t L × Slot s t b => a p.1*c p.1.1 p.2
  have eq : D*(w*coordSum (coeff e z L) a) =
      ∑ p, (f p:ℝ)*coeff e z (L+b) (g p) := by
    rw [Fintype.sum_prod_type]
    unfold coordSum
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show D*(w*((a i:ℝ)*coeff e z L i)) =
      (a i:ℝ)*monoVal z i.2*(D*(w*e i.1)) by unfold coeff;ring,← he i.1]
    unfold coordSum
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [g,f,coeff,Int.cast_mul,mono_mul]
    ring
  rw [eq]
  apply collect (coeff e z _) g key f (M := M*R)
  · rintro ⟨⟨i,u⟩,a'⟩ ⟨⟨j,v⟩,b'⟩ h1 h2
    simp only [key,Prod.mk.injEq] at h2
    obtain ⟨rfl,rfl⟩ := h2
    have this : u = v := join_cancel (congrArg Prod.snd h1)
    rw [this]
  · intro p
    unfold f
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (ha _) (hc _ _) (abs_nonneg _) (by positivity)
  · rw [Fintype.card_prod,Fintype.card_fin,card_slot]
    exact le_of_eq (by ring)

end PlanarPatterns
end
end

/- Patterns.Polynomial -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical
variable {s t L b R M : ℕ} {e : Fin s → ℝ} {z : Fin t → ℝ} {x y D : ℝ}

theorem coeff_prod (h : ∀ i j, D*(e i*e j) ∈ seriesBox e z b R)
    (hx : x ∈ seriesBox e z L M) (hy : y ∈ seriesBox e z L M) :
    D*(x*y) ∈ seriesBox e z (2*L+b) ((s*s*(s*b^t)*R)*L^t*M^2) := by
  rw [two_mul L]
  choose c hc he using fun i j => span_mem.mp (h i j)
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hx
  obtain ⟨u,hu,rfl⟩ := span_mem.mp hy
  let g : Slot s t L × Slot s t L × Slot s t b → Slot s t (L+L+b) :=
    fun p => (p.2.2.1,joinDeg (joinDeg p.1.2 p.2.1.2) p.2.2.2)
  let key := fun p : Slot s t L × Slot s t L × Slot s t b => (p.1,p.2.1.1,p.2.2)
  let f := fun p : Slot s t L × Slot s t L × Slot s t b => a p.1*u p.2.1*c p.1.1 p.2.1.1 p.2.2
  have eq : D*(coordSum (coeff e z L) a*coordSum (coeff e z L) u) =
      ∑ p, (f p:ℝ)*coeff e z (L+L+b) (g p) := by
    rw [Fintype.sum_prod_type]
    unfold coordSum
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [show D*((a i:ℝ)*coeff e z L i*((u j:ℝ)*coeff e z L j)) =
      (a i:ℝ)*u j*monoVal z i.2*monoVal z j.2*(D*(e i.1*e j.1)) by unfold coeff;ring,
      ← he i.1 j.1]
    unfold coordSum
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [g,f,coeff,Int.cast_mul,mono_mul]
    ring
  rw [eq]
  apply collect (coeff e z _) g key f (M := M*M*R)
  · rintro ⟨p,⟨i,v⟩,r⟩ ⟨q,⟨j,w⟩,d⟩ h1 h2
    simp only [key,Prod.mk.injEq] at h2
    obtain ⟨rfl,rfl,rfl⟩ := h2
    have hv : v = w := join_cancel' (join_cancel (congrArg Prod.snd h1))
    rw [hv]
  · intro p
    simp only [f,abs_mul,Nat.cast_mul]
    exact mul_le_mul (mul_le_mul (ha _) (hu _) (abs_nonneg _) (by positivity)) (hc _ _ _)
      (abs_nonneg _) (by positivity)
  · simp only [Slot,Degrees,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_words,card_range]
    exact le_of_eq (by ring)

theorem span_mono {α : Type} [Fintype α] {f : α → ℝ} (h : M ≤ R) :
    spanBox f M ⊆ spanBox f R := by
  intro w hw
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hw
  exact span_mem.mpr ⟨a,fun i => (ha i).trans (by exact_mod_cast h),rfl⟩

/-- Finite multiplication tables after clearing denominators, plus independence
of the e_i z^a. No bounds on the number of possible Gram entries are inputs. -/
structure Presentation (P : Finset ℂ) (e : Fin s → ℝ) (z : Fin t → ℝ) (b R : ℕ) (D : ℝ) : Prop where
  nz : D ≠ 0
  dim : 1 ≤ s
  independent : ∀ L, Function.Injective (coordSum (coeff e z L))
  table : ∀ i j, D*(e i*e j) ∈ seriesBox e z b R
  heights : ∀ h ∈ P, ∀ i,
    D*((1-h).re*e i) ∈ seriesBox e z b R ∧ D*((1-h).im*e i) ∈ seriesBox e z b R ∧
    D*(h.re*e i) ∈ seriesBox e z b R ∧ D*(h.im*e i) ∈ seriesBox e z b R

theorem Presentation.arithmetic {P : Finset ℂ} (h : Presentation P e z b R D) :
    Arithmetic P t s b (s*s*(s*b^t)*R) D (seriesBox e z) := by
  refine ⟨h.nz,h.dim,fun L M => ?_,fun {_ _ _} => span_neg,fun {_ _ _ _ _} => span_add,
    fun {_ _ _} => span_sum,fun {_ _ _ _} => coeff_prod h.table,?_⟩
  · unfold seriesBox
    rw [span_card (h.independent L),card_slot]
  intro w hw L M u hu
  have aux (a : ℝ) (ha : ∀ i, D*(a*e i) ∈ seriesBox e z b R) :
      D*(a*u) ∈ seriesBox e z (L+b) (s*s*(s*b^t)*R*M) := by
    have hs : s ≤ s*s := Nat.le_mul_of_pos_right _ h.dim
    exact span_mono (Nat.mul_le_mul_right M (Nat.mul_le_mul_right R
      (Nat.mul_le_mul_right _ hs))) (coeff_action a ha hu)
  exact ⟨aux _ (fun i => (h.heights w hw i).1),aux _ (fun i => (h.heights w hw i).2.1),
    aux _ (fun i => (h.heights w hw i).2.2.1),aux _ (fun i => (h.heights w hw i).2.2.2)⟩

theorem presented_rate {P : Finset ℂ} {m : ℕ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (h : Presentation P e z b R D) : Rate P m t :=
  arithmetic_rate h0 h1 hm hp h.arithmetic

end PlanarPatterns
end
end

/- Patterns.Fractions -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

variable {t L M N : ℕ} {z : Fin t → ℝ} {x y : ℝ}

def Zpoly (z : Fin t → ℝ) (x : ℝ) : Prop :=
  ∃ L M, x ∈ spanBox (fun u : Degrees t L => monoVal z u) M

theorem poly_widen (h : L ≤ N)
    (hx : x ∈ spanBox (fun u : Degrees t L => monoVal z u) M) :
    ∃ R, x ∈ spanBox (fun u : Degrees t N => monoVal z u) R := by
  obtain ⟨a,ha,rfl⟩ := span_mem.mp hx
  let g : Degrees t L → Degrees t N := fun u =>
    ⟨u.val,mem_words.mpr fun i => mem_range.mpr
      ((mem_range.mp (mem_words.mp u.property i)).trans_le h)⟩
  exact ⟨_,collect (fun u : Degrees t N => monoVal z u) g id a (fun _ _ _ he => he) ha le_rfl⟩

theorem poly_single (z : Fin t → ℝ) (u : Degrees t L) (a : ℤ) :
    Zpoly z ((a:ℝ)*monoVal z u) := by
  refine ⟨L,a.natAbs,span_mem.mpr ⟨fun i => if i = u then a else 0,fun i => ?_,?_⟩⟩
  · rw [Int.natCast_natAbs]
    dsimp only
    split
    · exact le_rfl
    · simp
  · simp [coordSum,ite_mul]

theorem poly_int (z : Fin t → ℝ) (a : ℤ) : Zpoly z (a:ℝ) := by
  let u : Degrees t 1 := ⟨fun _ => 0,mem_words.mpr (by simp)⟩
  simpa [monoVal,u] using poly_single z u a

theorem poly_var (z : Fin t → ℝ) (i : Fin t) : Zpoly z (z i) := by
  let u : Degrees t 2 := ⟨fun j => if i = j then 1 else 0,
    mem_words.mpr (by intro j; split <;> simp)⟩
  simpa [monoVal,u,apply_ite] using poly_single z u 1

theorem Zpoly.add (hx : Zpoly z x) (hy : Zpoly z y) : Zpoly z (x+y) := by
  obtain ⟨L,M,ha⟩ := hx
  obtain ⟨K,N,hb⟩ := hy
  obtain ⟨a,h1⟩ := poly_widen (le_max_left L K) ha
  obtain ⟨b,h2⟩ := poly_widen (le_max_right L K) hb
  exact ⟨_,_,span_add h1 h2⟩

theorem Zpoly.mul (hx : Zpoly z x) (hy : Zpoly z y) : Zpoly z (x*y) := by
  obtain ⟨L,M,ha⟩ := hx
  obtain ⟨K,N,hb⟩ := hy
  obtain ⟨a,ha',rfl⟩ := span_mem.mp ha
  obtain ⟨b,hb',rfl⟩ := span_mem.mp hb
  let g := fun p : Degrees t L × Degrees t K => joinDeg p.1 p.2
  let c := fun p : Degrees t L × Degrees t K => a p.1*b p.2
  have hc (p) : |c p| ≤ ((M*N:ℕ):ℤ) := by
    unfold c
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (ha' _) (hb' _) (abs_nonneg _) (by positivity)
  have he : coordSum (fun u : Degrees t L => monoVal z u) a *
      coordSum (fun u : Degrees t K => monoVal z u) b =
      ∑ i, (c i:ℝ)*monoVal z (g i) := by
    rw [Fintype.sum_prod_type]
    unfold coordSum
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [c,g,Int.cast_mul,mono_mul]
    ring
  rw [he]
  exact ⟨_,_,collect _ g id c (fun _ _ _ he' => he') hc le_rfl⟩

def quotientVal (z : Fin t → ℝ) (x : ℝ) : Prop :=
  ∃ d : ℝ, d ≠ 0 ∧ Zpoly z d ∧ Zpoly z (d*x)

abbrev baseField (z : Fin t → ℝ) := IntermediateField.adjoin ℚ (Set.range z)

theorem in_base (hx : x ∈ baseField z) : quotientVal z x := by
  have h1 : Zpoly z 1 := by simpa using poly_int z 1
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => quotientVal z x)
    ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i,rfl⟩
    exact ⟨1,one_ne_zero,h1,by simpa using poly_var z i⟩
  · intro r
    have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    refine ⟨r.den,hd,by simpa using poly_int z r.den,?_⟩
    rw [show algebraMap ℚ ℝ r = (r:ℝ) by simp,Rat.cast_def,mul_div_cancel₀ _ hd]
    exact poly_int z _
  · rintro u v _ _ ⟨a,ha,h1,h2⟩ ⟨b,hb,h3,h4⟩
    refine ⟨a*b,mul_ne_zero ha hb,h1.mul h3,?_⟩
    rw [show a*b*(u+v)=a*u*b+a*(b*v) by ring]
    exact (h2.mul h3).add (h1.mul h4)
  · rintro u _ ⟨a,ha,h1,h2⟩
    by_cases hu : u = 0
    · rw [hu,inv_zero]
      exact ⟨a,ha,h1,by simpa [hu] using h2⟩
    exact ⟨a*u,mul_ne_zero ha hu,h2,by rwa [mul_inv_cancel_right₀ hu]⟩
  · rintro u v _ _ ⟨a,ha,h1,h2⟩ ⟨b,hb,h3,h4⟩
    exact ⟨a*b,mul_ne_zero ha hb,h1.mul h3,by rw [mul_mul_mul_comm]; exact h2.mul h4⟩

end PlanarPatterns
end
end

/- Patterns.Coordinates -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical
variable {s t : ℕ} {z : Fin t → ℝ}

/-- A transcendence basis written as uniqueness of integer monomial
expansions, with no degree limit. -/
def Independent (z : Fin t → ℝ) : Prop :=
  ∀ L, Function.Injective (coordSum (fun u : Degrees t L => monoVal z u))

theorem common_denom (T : Finset (baseField z)) :
    ∃ D : ℝ, D ≠ 0 ∧ Zpoly z D ∧ ∀ x ∈ T, Zpoly z (D*(x:ℝ)) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simpa using poly_int z 1,by simp⟩
  | @insert a T _ ih =>
    obtain ⟨d,hd,hd',hh⟩ := ih
    obtain ⟨e,he,he',hu⟩ := in_base a.property
    refine ⟨d*e,mul_ne_zero hd he,hd'.mul he',fun y hy => ?_⟩
    rcases mem_insert.mp hy with rfl|h
    · rw [mul_assoc]
      exact hd'.mul hu
    rw [mul_right_comm]
    exact (hh y h).mul he'

theorem uniform_poly {α : Type} [Fintype α] (v : α → ℝ) (h : ∀ i, Zpoly z (v i)) :
    ∃ b R : ℕ, ∀ i, v i ∈ spanBox (fun u : Degrees t b => monoVal z u) R := by
  choose l m hm using h
  let b : ℕ := univ.sup l
  have hw (i) : ∃ R, v i ∈ spanBox (fun u : Degrees t b => monoVal z u) R :=
    poly_widen (le_sup (f := l) (mem_univ i)) (hm i)
  choose r hr using hw
  refine ⟨b,univ.sup r,fun i => ?_⟩
  exact span_mono (le_sup (f := r) (mem_univ i)) (hr i)

theorem simultaneous (T : Finset (baseField z)) :
    ∃ D : ℝ, D ≠ 0 ∧ ∃ b R : ℕ, ∀ x ∈ T,
      D*(x:ℝ) ∈ spanBox (fun u : Degrees t b => monoVal z u) R := by
  obtain ⟨D,hd,_,h⟩ := common_denom T
  obtain ⟨b,R,hR⟩ := uniform_poly (z := z) (fun x : T => D*(x.val:ℝ))
    (fun x => h x.val x.property)
  exact ⟨D,hd,b,R,fun x hx => hR ⟨x,hx⟩⟩

theorem independent_extension {K : IntermediateField (baseField z) ℝ}
    (e : Basis (Fin s) (baseField z) K) (hz : Independent z) (L : ℕ) :
    Function.Injective (coordSum (coeff (fun i => (e i:ℝ)) z L)) := by
  let Z : Fin t → baseField z := fun i =>
    ⟨z i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  let a := fun (v : Slot s t L → ℤ) (i : Fin s) =>
    ∑ j : Degrees t L, (v (i,j) : baseField z)*∏ k, (Z k)^(j.val k)
  have ha (v) (i) : (a v i : ℝ) =
      coordSum (fun u : Degrees t L => monoVal z u) (fun u => v (i,u)) := by
    simp [a,Z,coordSum,monoVal,IntermediateField.coe_sum,IntermediateField.coe_prod]
  have he (v) : ((e.equivFun.symm (a v) : K):ℝ) =
      coordSum (coeff (fun i => (e i:ℝ)) z L) v := by
    rw [Basis.equivFun_symm_apply,IntermediateField.coe_sum]
    simp only [IntermediateField.coe_smul]
    simp only [Algebra.smul_def,IntermediateField.algebraMap_apply,ha]
    unfold coordSum
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    unfold coeff
    ring
  intro u v h
  rw [← he,← he] at h
  have h' := e.equivFun.symm.injective (Subtype.ext h)
  funext p
  obtain ⟨i,j⟩ := p
  have hu := congrArg (fun x : baseField z => (x:ℝ)) (congrFun h' i)
  change (a u i : ℝ) = (a v i : ℝ) at hu
  rw [ha,ha] at hu
  exact congrFun (hz L hu) j

theorem expand_extension {K : IntermediateField (baseField z) ℝ}
    (e : Basis (Fin s) (baseField z) K) (T : Finset ℝ) (ht : ∀ x ∈ T, x ∈ K) :
    ∃ D : ℝ, D ≠ 0 ∧ ∃ b R : ℕ, ∀ x ∈ T, D*x ∈ seriesBox (fun i => (e i:ℝ)) z b R := by
  let a := fun x : T => e.repr ⟨x.val,ht _ x.property⟩
  let Q := univ.biUnion fun x : T => univ.image (fun i => a x i)
  obtain ⟨D,hd,b,R,h⟩ := simultaneous (z := z) Q
  refine ⟨D,hd,b,R,fun x hx => ?_⟩
  let u : T := ⟨x,hx⟩
  have hq (i) : a u i ∈ Q :=
    mem_biUnion.mpr ⟨u,mem_univ u,mem_image_of_mem (fun k => a u k) (mem_univ i)⟩
  choose w hw he using fun i => span_mem.mp (h _ (hq i))
  refine span_mem.mpr ⟨fun p => w p.1 p.2,fun p => hw _ _,?_⟩
  have hb : ∑ i, (a u i : ℝ)*(e i:ℝ) = x := by
    have h' := congrArg (fun v : K => (v:ℝ)) (e.sum_repr ⟨x,ht _ hx⟩)
    simp only [IntermediateField.coe_sum,IntermediateField.coe_smul,Algebra.smul_def,
      IntermediateField.algebraMap_apply] at h'
    exact h'
  unfold coordSum
  rw [Fintype.sum_prod_type,← hb,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,← he i]
  unfold coordSum
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  unfold coeff
  ring

end PlanarPatterns
end
end

/- Patterns.Quantitative -/
section
open Finset Filter
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem extension_rate {P : Finset ℂ} {m t : ℕ} {z : Fin t → ℝ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (hz : Independent z)
    (K : IntermediateField (baseField z) ℝ) [FiniteDimensional (baseField z) K]
    (hk : ∀ h ∈ P, h.re ∈ K ∧ h.im ∈ K) : Rate P m t := by
  let s := Module.finrank (baseField z) K
  let e := Module.finBasis (baseField z) K
  let v := fun i : Fin s => (e i : ℝ)
  have hs : 1 ≤ s := Module.finrank_pos
  let A := fun h : ℂ => ({(1-h).re,(1-h).im,h.re,h.im} : Finset ℝ)
  let U := univ.image v ∪ P.biUnion A
  let T := (U ×ˢ univ.image v).image (fun p => p.1*p.2)
  have hv (x) (hx : x ∈ univ.image v) : x ∈ K := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  have hu (x) (hx : x ∈ U) : x ∈ K := by
    rcases mem_union.mp hx with h|h
    · exact hv x h
    obtain ⟨h,hh,ha⟩ := mem_biUnion.mp h
    obtain ⟨hr,hi⟩ := hk h hh
    simp only [A,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · simpa using K.sub_mem K.one_mem hr
    · simpa using K.neg_mem hi
    · exact hr
    · exact hi
  have ht (z) (hz : z ∈ T) : z ∈ K := by
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hz
    exact K.mul_mem (hu _ (mem_product.mp h).1) (hv _ (mem_product.mp h).2)
  obtain ⟨D,hd,b,R,hr⟩ := expand_extension e T ht
  have hh (x) (hx : x ∈ U) (i) : D*(x*v i) ∈ seriesBox v z b R :=
    hr _ (mem_image.mpr ⟨(x,v i),mem_product.mpr ⟨hx,mem_image_of_mem v (mem_univ i)⟩,rfl⟩)
  have ha : Presentation P v z b R D := by
    refine ⟨hd,hs,independent_extension e hz,?_,?_⟩
    · exact fun i => hh _ (mem_union_left _ (mem_image_of_mem v (mem_univ i)))
    intro w hw i
    have aux (a : ℝ) (ha : a ∈ A w) : D*(a*v i) ∈ seriesBox v z b R :=
      hh a (mem_union_right _ (mem_biUnion.mpr ⟨w,hw,ha⟩)) i
    exact ⟨aux _ (by simp [A]),aux _ (by simp [A]),aux _ (by simp [A]),aux _ (by simp [A])⟩
  exact presented_rate h0 h1 hm hp ha

/-- Quantitative theorem for the coordinates in any algebraic extension
of a field generated by t algebraically independent real numbers. -/
theorem transcendence_rate {P : Finset ℂ} {m t : ℕ} {z : Fin t → ℝ}
    (h0 : (0 : ℂ) ∈ P) (h1 : (1 : ℂ) ∈ P) (hm : 3 ≤ m) (hp : Cap P m)
    (hz : Independent z)
    (halg : ∀ h ∈ P, IsAlgebraic (baseField z) h.re ∧ IsAlgebraic (baseField z) h.im) :
    Rate P m t := by
  let T := P.image Complex.re ∪ P.image Complex.im
  let K := IntermediateField.adjoin (baseField z) (T : Set ℝ)
  have hi : ∀ x ∈ (T : Set ℝ), IsIntegral (baseField z) x := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (halg z hz).1.isIntegral
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (halg z hz).2.isIntegral
  haveI : FiniteDimensional (baseField z) K := IntermediateField.finiteDimensional_adjoin hi
  apply extension_rate h0 h1 hm hp hz K
  intro h hh
  exact ⟨IntermediateField.subset_adjoin (baseField z) (T : Set ℝ)
    (mem_union_left _ (mem_image_of_mem _ hh)),IntermediateField.subset_adjoin (baseField z) (T : Set ℝ)
    (mem_union_right _ (mem_image_of_mem _ hh))⟩

/-- The basis may be chosen in the real coordinate field of any normalization. -/
theorem quantitative {P Q : Finset ℂ} {m t : ℕ} {z : Fin t → ℝ}
    (h0 : (0 : ℂ) ∈ Q) (h1 : (1 : ℂ) ∈ Q) (hm : 3 ≤ m) (hp : Cap Q m)
    (hn : ∀ R, Direct Q R → Direct P R) (hz : Independent z)
    (halg : ∀ h ∈ Q, IsAlgebraic (baseField z) h.re ∧ IsAlgebraic (baseField z) h.im) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C, Realizes P m n C ∧
      (n:ℝ)^2 * Real.exp (-K * (Real.log n)^(((t:ℝ)+1)/(t+2))) ≤ C.card := by
  obtain ⟨K,hK,hh⟩ := rate_preimage hn (transcendence_rate h0 h1 hm hp hz halg)
  exact ⟨K,hK,eventually_atTop.mp hh⟩

end PlanarPatterns
end
end

/- Patterns.Evaluate -/
section
open Finset
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem from_aeval {t : ℕ} {z : Fin t → ℝ}
    (h : Function.Injective (MvPolynomial.aeval z : MvPolynomial (Fin t) ℚ →ₐ[ℚ] ℝ)) :
    Independent z := by
  intro L a b eq
  let d : Degrees t L → (Fin t →₀ ℕ) := fun i => Finsupp.equivFunOnFinite.symm i.val
  have hd : Function.Injective d :=
    fun _ _ e => Subtype.ext (Finsupp.equivFunOnFinite.symm.injective e)
  let F (v : Degrees t L → ℤ) : MvPolynomial (Fin t) ℚ :=
    ∑ i, MvPolynomial.monomial (d i) (v i : ℚ)
  have hf (v : Degrees t L → ℤ) : MvPolynomial.aeval z (F v) =
      coordSum (fun u : Degrees t L => monoVal z u) v := by
    unfold F coordSum
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
    simp [monoVal,d]
  have hc (v : Degrees t L → ℤ) (i : Degrees t L) :
      MvPolynomial.coeff (d i) (F v) = (v i : ℚ) := by
    unfold F
    rw [MvPolynomial.coeff_sum]
    simp [MvPolynomial.coeff_monomial,hd.eq_iff]
  have hab : F a = F b := h (by rw [hf,hf,eq])
  funext i
  have hij := (hc a i).symm.trans ((congrArg (MvPolynomial.coeff (d i)) hab).trans (hc b i))
  exact_mod_cast hij

theorem generated_algebraic (K : IntermediateField ℚ ℝ) (s : Set K)
    (h : ∀ x : K, x ∈ IntermediateField.adjoin ℚ s) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ s) K := by
  constructor
  intro x
  obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp (h x)
  have a1 : IsAlgebraic (Algebra.adjoin ℚ s) a := isAlgebraic_algebraMap (A:=K)
    (⟨a,ha⟩ : Algebra.adjoin ℚ s)
  have b1 : IsAlgebraic (Algebra.adjoin ℚ s) b := isAlgebraic_algebraMap (A:=K)
    (⟨b,hb⟩ : Algebra.adjoin ℚ s)
  rw [div_eq_mul_inv]
  exact a1.mul (IsAlgebraic.inv_iff.mpr b1)

theorem generated_field (S : Set ℝ) :
    let K := IntermediateField.adjoin ℚ S
    ∀ x : K, x ∈ IntermediateField.adjoin ℚ (K.val ⁻¹' S) := by
  intro K x
  have he : K.val '' (K.val ⁻¹' S) = S := by
    ext u
    exact ⟨fun ⟨_,hx,h⟩ => h ▸ (show _ ∈ S from hx),
      fun hu => ⟨⟨u,IntermediateField.subset_adjoin ℚ S hu⟩,hu,rfl⟩⟩
  have hx : K.val x ∈ (IntermediateField.adjoin ℚ (K.val ⁻¹' S)).map K.val := by
    rw [IntermediateField.adjoin_map,he]
    exact x.property
  obtain ⟨y,hy,heq⟩ := hx
  exact K.val.injective heq ▸ hy

end PlanarPatterns
end
end

/- Patterns.Degree -/
section
open Finset Filter
noncomputable section
namespace PlanarPatterns
open scoped Classical

theorem finite_basis {S : Set ℝ} (hs : S.Finite) :
    let K := IntermediateField.adjoin ℚ S
    ∃ (t : ℕ) (z : Fin t → K), IsTranscendenceBasis ℚ z ∧ Algebra.trdeg ℚ K = t := by
  intro K
  let s : Set K := K.val ⁻¹' S
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) K :=
    generated_algebraic K s (generated_field S)
  obtain ⟨b,hb,hi⟩ := exists_isTranscendenceBasis_subset (R:=ℚ) s
  have hf : b.Finite := (hs.preimage K.val.injective.injOn).subset hb
  letI := hf.fintype
  let e : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  refine ⟨_,_,(isTranscendenceBasis_equiv e).mpr hi,?_⟩
  rw [← hi.cardinalMk_eq_trdeg,Cardinal.mk_fintype]

theorem basis_independent {K : IntermediateField ℚ ℝ} {t : ℕ} {z : Fin t → K}
    (h : IsTranscendenceBasis ℚ z) : Independent (K.val ∘ z) := by
  apply from_aeval
  rw [← algebraicIndependent_iff_injective_aeval]
  apply h.1.ringHom_of_comp_eq (RingHom.id ℚ) K.val Function.surjective_id K.val.injective
  ext x
  exact (K.val.commutes x).symm

theorem basis_algebraic {K : IntermediateField ℚ ℝ} {t : ℕ} {z : Fin t → K}
    (h : IsTranscendenceBasis ℚ z) {x : ℝ} (hx : x ∈ K) :
    IsAlgebraic (baseField (K.val ∘ z)) x := by
  let A := IntermediateField.adjoin ℚ (Set.range z)
  let B := baseField (K.val ∘ z)
  have he : A.map K.val = B := by
    unfold A B baseField
    rw [IntermediateField.adjoin_map,Set.range_comp]
  have ha (u : A) : K.val u ∈ B := by
    rw [← he]
    exact ⟨u.val,u.property,rfl⟩
  let f : A →+* B := {
    toFun := fun a => ⟨K.val a,ha a⟩
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  haveI := h.isAlgebraic_field
  have hh : IsAlgebraic A (⟨x,hx⟩ : K) := Algebra.IsAlgebraic.isAlgebraic _
  exact hh.ringHom_of_comp_eq f K.val f.injective rfl

abbrev coords (Q : Finset ℂ) := Q.image Complex.re ∪ Q.image Complex.im
abbrev coordinateField (Q : Finset ℂ) := IntermediateField.adjoin ℚ (coords Q : Set ℝ)

theorem coordinate_rate {Q : Finset ℂ} {m : ℕ} (h0 : (0 : ℂ) ∈ Q)
    (h1 : (1 : ℂ) ∈ Q) (hm : 3 ≤ m) (hp : Cap Q m) :
    ∃ t : ℕ, Algebra.trdeg ℚ (coordinateField Q) = t ∧ Rate Q m t := by
  obtain ⟨t,z,hz,ht⟩ := finite_basis (coords Q).finite_toSet
  refine ⟨t,ht,transcendence_rate h0 h1 hm hp (basis_independent hz) ?_⟩
  intro x hx
  exact ⟨basis_algebraic hz (IntermediateField.subset_adjoin ℚ _
    (mem_union_left _ (mem_image_of_mem _ hx))),
    basis_algebraic hz (IntermediateField.subset_adjoin ℚ _
    (mem_union_right _ (mem_image_of_mem _ hx)))⟩

theorem trdeg_rate {P Q : Finset ℂ} {m : ℕ}
    (h0 : (0 : ℂ) ∈ Q) (h1 : (1 : ℂ) ∈ Q) (hm : 3 ≤ m) (hp : Cap Q m)
    (hn : ∀ R, Direct Q R → Direct P R) :
    ∃ t : ℕ, Algebra.trdeg ℚ (coordinateField Q) = t ∧
      ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C, Realizes P m n C ∧
        (n:ℝ)^2 * Real.exp (-K * (Real.log n)^(((t:ℝ)+1)/(t+2))) ≤ C.card := by
  obtain ⟨t,ht,hr⟩ := coordinate_rate h0 h1 hm hp
  obtain ⟨K,hK,hh⟩ := rate_preimage hn hr
  exact ⟨t,ht,K,hK,eventually_atTop.mp hh⟩

theorem normalized_rate {P : Finset ℂ} {m : ℕ} (hsize : 2 ≤ P.card)
    (hm : 3 ≤ m) (hp : Cap P m) :
    ∃ Q : Finset ℂ, Direct P Q ∧ (0 : ℂ) ∈ Q ∧ (1 : ℂ) ∈ Q ∧ Cap Q m ∧
      (∀ R, Direct Q R → Direct P R) ∧
      ∃ t : ℕ, Algebra.trdeg ℚ (coordinateField Q) = t ∧
        ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ C, Realizes P m n C ∧
          (n:ℝ)^2 * Real.exp (-K * (Real.log n)^(((t:ℝ)+1)/(t+2))) ≤ C.card := by
  obtain ⟨Q,h0,h1,hc,hn⟩ := normalize P hsize hp
  have hd : Direct P Q := hn Q ⟨0,1,one_ne_zero,by simp⟩
  exact ⟨Q,hd,h0,h1,hc,hn,trdeg_rate h0 h1 hm hc hn⟩

end PlanarPatterns
end
end

#check PlanarPatterns.affine_lift
#print axioms PlanarPatterns.affine_lift
#check PlanarPatterns.nonzero_slope
#print axioms PlanarPatterns.nonzero_slope
#check PlanarPatterns.unlabelled_count
#print axioms PlanarPatterns.unlabelled_count
#check PlanarPatterns.largest_class
#print axioms PlanarPatterns.largest_class
#check PlanarPatterns.chord_identity
#print axioms PlanarPatterns.chord_identity
#check PlanarPatterns.sphere_chord
#print axioms PlanarPatterns.sphere_chord
#check PlanarPatterns.gram_identity
#print axioms PlanarPatterns.gram_identity
#check PlanarPatterns.gram_class
#print axioms PlanarPatterns.gram_class
#check PlanarPatterns.quad_avoid
#print axioms PlanarPatterns.quad_avoid
#check PlanarPatterns.unit_form
#print axioms PlanarPatterns.unit_form
#check PlanarPatterns.detects_noncollinear
#print axioms PlanarPatterns.detects_noncollinear
#check PlanarPatterns.generic_line
#print axioms PlanarPatterns.generic_line
#check PlanarPatterns.generic_form
#print axioms PlanarPatterns.generic_form
#check PlanarPatterns.projection
#print axioms PlanarPatterns.projection
#check PlanarPatterns.line_test
#print axioms PlanarPatterns.line_test
#check PlanarPatterns.off_lines
#print axioms PlanarPatterns.off_lines
#check PlanarPatterns.pad_one
#print axioms PlanarPatterns.pad_one
#check PlanarPatterns.pad
#print axioms PlanarPatterns.pad
#check PlanarPatterns.sphere_line
#print axioms PlanarPatterns.sphere_line
#check PlanarPatterns.cap_lift
#print axioms PlanarPatterns.cap_lift
#check PlanarPatterns.mem_cloud
#print axioms PlanarPatterns.mem_cloud
#check PlanarPatterns.thin_copies
#print axioms PlanarPatterns.thin_copies
#check PlanarPatterns.realize_lift
#print axioms PlanarPatterns.realize_lift
#check PlanarPatterns.normalize
#print axioms PlanarPatterns.normalize
#check PlanarPatterns.card_words
#print axioms PlanarPatterns.card_words
#check PlanarPatterns.mem_words
#print axioms PlanarPatterns.mem_words
#check PlanarPatterns.count_sum
#print axioms PlanarPatterns.count_sum
#check PlanarPatterns.count_product
#print axioms PlanarPatterns.count_product
#check PlanarPatterns.monomials_size
#print axioms PlanarPatterns.monomials_size
#check PlanarPatterns.alphabet_size
#print axioms PlanarPatterns.alphabet_size
#check PlanarPatterns.mul_monomial
#print axioms PlanarPatterns.mul_monomial
#check PlanarPatterns.mix
#print axioms PlanarPatterns.mix
#check PlanarPatterns.alphabet_two
#print axioms PlanarPatterns.alphabet_two
#check PlanarPatterns.beats_poly
#print axioms PlanarPatterns.beats_poly
#check PlanarPatterns.log_alphabet
#print axioms PlanarPatterns.log_alphabet
#check PlanarPatterns.slow_step
#print axioms PlanarPatterns.slow_step
#check PlanarPatterns.alphabets
#print axioms PlanarPatterns.alphabets
#check PlanarPatterns.finite_bound
#print axioms PlanarPatterns.finite_bound
#check PlanarPatterns.scale
#print axioms PlanarPatterns.scale
#check PlanarPatterns.choose_alphabets
#print axioms PlanarPatterns.choose_alphabets
#check PlanarPatterns.fixed_cap
#print axioms PlanarPatterns.fixed_cap
#check PlanarPatterns.conjecture_one
#print axioms PlanarPatterns.conjecture_one
#check PlanarPatterns.power_shift
#print axioms PlanarPatterns.power_shift
#check PlanarPatterns.budget_lower
#print axioms PlanarPatterns.budget_lower
#check PlanarPatterns.choose_budget
#print axioms PlanarPatterns.choose_budget
#check PlanarPatterns.root_power
#print axioms PlanarPatterns.root_power
#check PlanarPatterns.log_budget
#print axioms PlanarPatterns.log_budget
#check PlanarPatterns.from_scales
#print axioms PlanarPatterns.from_scales
#check PlanarPatterns.gram_finite
#print axioms PlanarPatterns.gram_finite
#check PlanarPatterns.box_scales
#print axioms PlanarPatterns.box_scales
#check PlanarPatterns.from_boxes
#print axioms PlanarPatterns.from_boxes
#check PlanarPatterns.plane_mem
#print axioms PlanarPatterns.plane_mem
#check PlanarPatterns.plane_card
#print axioms PlanarPatterns.plane_card
#check PlanarPatterns.unscale_mem
#print axioms PlanarPatterns.unscale_mem
#check PlanarPatterns.Arithmetic.closed
#print axioms PlanarPatterns.Arithmetic.closed
#check PlanarPatterns.Arithmetic.grams
#print axioms PlanarPatterns.Arithmetic.grams
#check PlanarPatterns.gram_size
#print axioms PlanarPatterns.gram_size
#check PlanarPatterns.Arithmetic.boxes
#print axioms PlanarPatterns.Arithmetic.boxes
#check PlanarPatterns.arithmetic_rate
#print axioms PlanarPatterns.arithmetic_rate
#check PlanarPatterns.in_lattice
#print axioms PlanarPatterns.in_lattice
#check PlanarPatterns.lattice_card
#print axioms PlanarPatterns.lattice_card
#check PlanarPatterns.lattice_neg
#print axioms PlanarPatterns.lattice_neg
#check PlanarPatterns.lattice_add
#print axioms PlanarPatterns.lattice_add
#check PlanarPatterns.lattice_sum
#print axioms PlanarPatterns.lattice_sum
#check PlanarPatterns.lattice_mul
#print axioms PlanarPatterns.lattice_mul
#check PlanarPatterns.lattice_mono
#print axioms PlanarPatterns.lattice_mono
#check PlanarPatterns.lattice_action
#print axioms PlanarPatterns.lattice_action
#check PlanarPatterns.lattice_product
#print axioms PlanarPatterns.lattice_product
#check PlanarPatterns.clear_rat
#print axioms PlanarPatterns.clear_rat
#check PlanarPatterns.lin_inj
#print axioms PlanarPatterns.lin_inj
#check PlanarPatterns.field_clear
#print axioms PlanarPatterns.field_clear
#check PlanarPatterns.number_field_rate
#print axioms PlanarPatterns.number_field_rate
#check PlanarPatterns.algebraic_rate
#print axioms PlanarPatterns.algebraic_rate
#check PlanarPatterns.rate_preimage
#print axioms PlanarPatterns.rate_preimage
#check PlanarPatterns.span_mem
#print axioms PlanarPatterns.span_mem
#check PlanarPatterns.span_card
#print axioms PlanarPatterns.span_card
#check PlanarPatterns.span_neg
#print axioms PlanarPatterns.span_neg
#check PlanarPatterns.span_add
#print axioms PlanarPatterns.span_add
#check PlanarPatterns.span_sum
#print axioms PlanarPatterns.span_sum
#check PlanarPatterns.collect
#print axioms PlanarPatterns.collect
#check PlanarPatterns.card_slot
#print axioms PlanarPatterns.card_slot
#check PlanarPatterns.join_cancel
#print axioms PlanarPatterns.join_cancel
#check PlanarPatterns.join_cancel'
#print axioms PlanarPatterns.join_cancel'
#check PlanarPatterns.mono_mul
#print axioms PlanarPatterns.mono_mul
#check PlanarPatterns.coeff_action
#print axioms PlanarPatterns.coeff_action
#check PlanarPatterns.coeff_prod
#print axioms PlanarPatterns.coeff_prod
#check PlanarPatterns.span_mono
#print axioms PlanarPatterns.span_mono
#check PlanarPatterns.Presentation.arithmetic
#print axioms PlanarPatterns.Presentation.arithmetic
#check PlanarPatterns.presented_rate
#print axioms PlanarPatterns.presented_rate
#check PlanarPatterns.poly_widen
#print axioms PlanarPatterns.poly_widen
#check PlanarPatterns.poly_single
#print axioms PlanarPatterns.poly_single
#check PlanarPatterns.poly_int
#print axioms PlanarPatterns.poly_int
#check PlanarPatterns.poly_var
#print axioms PlanarPatterns.poly_var
#check PlanarPatterns.Zpoly.add
#print axioms PlanarPatterns.Zpoly.add
#check PlanarPatterns.Zpoly.mul
#print axioms PlanarPatterns.Zpoly.mul
#check PlanarPatterns.in_base
#print axioms PlanarPatterns.in_base
#check PlanarPatterns.common_denom
#print axioms PlanarPatterns.common_denom
#check PlanarPatterns.uniform_poly
#print axioms PlanarPatterns.uniform_poly
#check PlanarPatterns.simultaneous
#print axioms PlanarPatterns.simultaneous
#check PlanarPatterns.independent_extension
#print axioms PlanarPatterns.independent_extension
#check PlanarPatterns.expand_extension
#print axioms PlanarPatterns.expand_extension
#check PlanarPatterns.extension_rate
#print axioms PlanarPatterns.extension_rate
#check PlanarPatterns.transcendence_rate
#print axioms PlanarPatterns.transcendence_rate
#check PlanarPatterns.quantitative
#print axioms PlanarPatterns.quantitative
#check PlanarPatterns.from_aeval
#print axioms PlanarPatterns.from_aeval
#check PlanarPatterns.generated_algebraic
#print axioms PlanarPatterns.generated_algebraic
#check PlanarPatterns.generated_field
#print axioms PlanarPatterns.generated_field
#check PlanarPatterns.finite_basis
#print axioms PlanarPatterns.finite_basis
#check PlanarPatterns.basis_independent
#print axioms PlanarPatterns.basis_independent
#check PlanarPatterns.basis_algebraic
#print axioms PlanarPatterns.basis_algebraic
#check PlanarPatterns.coordinate_rate
#print axioms PlanarPatterns.coordinate_rate
#check PlanarPatterns.trdeg_rate
#print axioms PlanarPatterns.trdeg_rate
#check PlanarPatterns.normalized_rate
#print axioms PlanarPatterns.normalized_rate
#print PlanarPatterns.Cap
#print PlanarPatterns.Straight
#print PlanarPatterns.Realizes
#print PlanarPatterns.Thin
#print PlanarPatterns.Direct
#print PlanarPatterns.Rate
#print PlanarPatterns.Independent
#print PlanarPatterns.baseField
#print PlanarPatterns.monoVal
#print PlanarPatterns.coordSum
#print PlanarPatterns.Degrees
#print PlanarPatterns.coords
#print PlanarPatterns.coordinateField

module

public import C36aUB.PeriodicReduction
public import C36aUB.SU2Harmonics
public import C36aUB.LegendreS2PosDef
public import C36aUB.ChebSOSCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import C36aUB.ProdTriePoly


@[expose] public section

noncomputable section

namespace SpherePacking4DC36a

open scoped BigOperators

theorem bvS_diag (k : ℕ) (c : ℝ) : bvS k c c 1 = (1 - c ^ 2) ^ k := by
  unfold bvS
  have hsub : (1 : ℝ) - c * c = 1 - c ^ 2 := by ring
  rw [hsub]
  set q : ℝ := 1 - c ^ 2
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [homLeg3]
    | 1 => simp [homLeg3]
    | n + 2 =>
      simp only [homLeg3, ih (n + 1) (by omega), ih n (by omega)]
      have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne]
      ring

theorem bvS_diag_nonneg (k : ℕ) {c : ℝ} (hlo : -1 ≤ c) (hhi : c ≤ 1) :
    0 ≤ bvS k c c 1 := by
  rw [bvS_diag]
  have hq : 0 ≤ 1 - c ^ 2 := by nlinarith
  exact pow_nonneg hq k

theorem gram_homChebU_posDef {ι : Type*} (s : Finset ι) (l m r : ℕ)
    (L : Fin m → Fin r → ℝ) (p : ι → Fin m → ℝ) (x : ι → Fin 4 → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
        homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) := by
  have hrew :
      (∑ i ∈ s, ∑ j ∈ s,
        (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
          homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j))) =
      ∑ q : Fin r, ∑ i ∈ s, ∑ j ∈ s,
        (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
          homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) := by
    have hinner : ∀ i j : ι,
        (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
            homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) =
          ∑ q : Fin r,
            ((∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
              homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j))) := by
      intro i j
      have hfactor :
          (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) =
          ∑ q : Fin r, (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) := by
        trans (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin r, (p i a * L a q) * (p j b * L b q))
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _
          ring
        · calc
            (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin r, (p i a * L a q) * (p j b * L b q))
              = ∑ ab : Fin m × Fin m, ∑ q : Fin r, (p i ab.1 * L ab.1 q) * (p j ab.2 * L ab.2 q) := by
                  simp only [Fintype.sum_prod_type]
            _ = ∑ q : Fin r, ∑ ab : Fin m × Fin m, (p i ab.1 * L ab.1 q) * (p j ab.2 * L ab.2 q) :=
                  Finset.sum_comm
            _ = ∑ q : Fin r, ∑ a : Fin m, ∑ b : Fin m, (p i a * L a q) * (p j b * L b q) := by
                  apply Finset.sum_congr rfl; intro q _
                  simp only [Fintype.sum_prod_type]
            _ = ∑ q : Fin r, (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) := by
                  apply Finset.sum_congr rfl; intro q _
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro a _
                  rw [Finset.mul_sum]
      rw [hfactor, Finset.sum_mul]
    simp_rw [hinner]
    calc
      (∑ i ∈ s, ∑ j ∈ s, ∑ q : Fin r,
          (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
            homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)))
        = ∑ ij ∈ s ×ˢ s, ∑ q : Fin r,
            (∑ a : Fin m, p ij.1 a * L a q) * (∑ b : Fin m, p ij.2 b * L b q) *
              homChebU l (normSq4 (x ij.1)) (normSq4 (x ij.2)) (dot4 (x ij.1) (x ij.2)) := by
            simp only [Finset.sum_product]
      _ = ∑ q : Fin r, ∑ ij ∈ s ×ˢ s,
            (∑ a : Fin m, p ij.1 a * L a q) * (∑ b : Fin m, p ij.2 b * L b q) *
              homChebU l (normSq4 (x ij.1)) (normSq4 (x ij.2)) (dot4 (x ij.1) (x ij.2)) :=
            Finset.sum_comm
      _ = ∑ q : Fin r, ∑ i ∈ s, ∑ j ∈ s,
            (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
              homChebU l (normSq4 (x i)) (normSq4 (x j)) (dot4 (x i) (x j)) := by
            apply Finset.sum_congr rfl; intro q _
            simp only [Finset.sum_product]
  rw [hrew]
  exact Finset.sum_nonneg (fun q _ => homChebU_posDef s l x (fun i => ∑ a : Fin m, p i a * L a q))

theorem gram_bvS_posDef {ι : Type*} (s : Finset ι) {k : ℕ} (hk : k ≤ 9) (m r : ℕ)
    (L : Fin m → Fin r → ℝ) (p : ι → Fin m → ℝ)
    (e : Fin 4 → ℝ) (he : normSq4 e = 1)
    (u : ι → Fin 4 → ℝ) (hu : ∀ i ∈ s, normSq4 (u i) = 1) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
        bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)) := by
  have hrew :
      (∑ i ∈ s, ∑ j ∈ s,
        (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
          bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j))) =
      ∑ q : Fin r, ∑ i ∈ s, ∑ j ∈ s,
        (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
          bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)) := by
    have hinner : ∀ i j : ι,
        (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) *
            bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)) =
          ∑ q : Fin r,
            ((∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
              bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j))) := by
      intro i j
      have hfactor :
          (∑ a : Fin m, ∑ b : Fin m, p i a * p j b * (∑ q : Fin r, L a q * L b q)) =
          ∑ q : Fin r, (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) := by
        trans (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin r, (p i a * L a q) * (p j b * L b q))
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q _
          ring
        · calc
            (∑ a : Fin m, ∑ b : Fin m, ∑ q : Fin r, (p i a * L a q) * (p j b * L b q))
              = ∑ ab : Fin m × Fin m, ∑ q : Fin r, (p i ab.1 * L ab.1 q) * (p j ab.2 * L ab.2 q) := by
                  simp only [Fintype.sum_prod_type]
            _ = ∑ q : Fin r, ∑ ab : Fin m × Fin m, (p i ab.1 * L ab.1 q) * (p j ab.2 * L ab.2 q) :=
                  Finset.sum_comm
            _ = ∑ q : Fin r, ∑ a : Fin m, ∑ b : Fin m, (p i a * L a q) * (p j b * L b q) := by
                  apply Finset.sum_congr rfl; intro q _
                  simp only [Fintype.sum_prod_type]
            _ = ∑ q : Fin r, (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) := by
                  apply Finset.sum_congr rfl; intro q _
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro a _
                  rw [Finset.mul_sum]
      rw [hfactor, Finset.sum_mul]
    simp_rw [hinner]
    calc
      (∑ i ∈ s, ∑ j ∈ s, ∑ q : Fin r,
          (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
            bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)))
        = ∑ ij ∈ s ×ˢ s, ∑ q : Fin r,
            (∑ a : Fin m, p ij.1 a * L a q) * (∑ b : Fin m, p ij.2 b * L b q) *
              bvS k (dot4 e (u ij.1)) (dot4 e (u ij.2)) (dot4 (u ij.1) (u ij.2)) := by
            simp only [Finset.sum_product]
      _ = ∑ q : Fin r, ∑ ij ∈ s ×ˢ s,
            (∑ a : Fin m, p ij.1 a * L a q) * (∑ b : Fin m, p ij.2 b * L b q) *
              bvS k (dot4 e (u ij.1)) (dot4 e (u ij.2)) (dot4 (u ij.1) (u ij.2)) :=
            Finset.sum_comm
      _ = ∑ q : Fin r, ∑ i ∈ s, ∑ j ∈ s,
            (∑ a : Fin m, p i a * L a q) * (∑ b : Fin m, p j b * L b q) *
              bvS k (dot4 e (u i)) (dot4 e (u j)) (dot4 (u i) (u j)) := by
            apply Finset.sum_congr rfl; intro q _
            simp only [Finset.sum_product]
  rw [hrew]
  exact Finset.sum_nonneg (fun q _ => bvS_posDef s hk e he u hu (fun i => ∑ a : Fin m, p i a * L a q))

theorem sum_offdiag_bv_sym {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (K : ι → ι → ℝ) (hK : ∀ u v, K u v = K v u) :
    (∑ u ∈ s, ∑ v ∈ s.erase u, w u * (w v * w v * K u v)) =
      ∑ u ∈ s, ∑ v ∈ s.erase u, w u * w v * ((w u + w v) / 2) * K u v := by
  have hswap :
      (∑ u ∈ s, ∑ v ∈ s.erase u, w u * (w v * w v * K u v)) =
      (∑ u ∈ s, ∑ v ∈ s.erase u, w v * (w u * w u * K u v)) := by
    have h1 : ∀ f : ι → ι → ℝ,
        (∑ u ∈ s, ∑ v ∈ s.erase u, f u v) =
          ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2), f p.1 p.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp [Finset.mem_erase, eq_comm, and_comm]
    rw [h1, h1]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2⟩
    · intro p₁ _ p₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, Ne.symm hp.2⟩
    · intro p _
      rw [hK p.1 p.2]
  have havg :
      2 * (∑ u ∈ s, ∑ v ∈ s.erase u, w u * (w v * w v * K u v)) =
        2 * (∑ u ∈ s, ∑ v ∈ s.erase u, w u * w v * ((w u + w v) / 2) * K u v) := by
    calc
      2 * (∑ u ∈ s, ∑ v ∈ s.erase u, w u * (w v * w v * K u v))
        = (∑ u ∈ s, ∑ v ∈ s.erase u, w u * (w v * w v * K u v)) +
          (∑ u ∈ s, ∑ v ∈ s.erase u, w v * (w u * w u * K u v)) := by
            rw [← hswap]; ring
      _ = ∑ u ∈ s, ∑ v ∈ s.erase u, (w u * (w v * w v * K u v) + w v * (w u * w u * K u v)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro u _
            rw [← Finset.sum_add_distrib]
      _ = 2 * (∑ u ∈ s, ∑ v ∈ s.erase u, w u * w v * ((w u + w v) / 2) * K u v) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro v _
            ring
  linarith

theorem sum_distinct_triples_nonpos {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ u ∈ s, 0 ≤ w u)
    (S : ι → ι → ι → ℝ)
    (hS : ∀ u ∈ s, ∀ v ∈ s, ∀ z ∈ s, u ≠ v → u ≠ z → v ≠ z →
      S u v z + S v z u + S z u v ≤ 0) :
    (∑ u ∈ s, ∑ v ∈ s.erase u, ∑ z ∈ (s.erase u).erase v,
      w u * w v * w z * S u v z) ≤ 0 := by
  let T3 : Finset ((ι × ι) × ι) :=
    ((s ×ˢ s) ×ˢ s).filter (fun q => q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2)
  have htoT3 : ∀ f : ι → ι → ι → ℝ,
      (∑ u ∈ s, ∑ v ∈ s.erase u, ∑ z ∈ (s.erase u).erase v, f u v z) =
        ∑ q ∈ T3, f q.1.1 q.1.2 q.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro u _
    have hstep1 : ∀ v ∈ s,
        (∑ z ∈ s, if u ≠ v ∧ u ≠ z ∧ v ≠ z then f u v z else 0) =
          if u ≠ v then ∑ z ∈ (s.erase u).erase v, f u v z else 0 := by
      intro v _
      split_ifs with huv
      · have hsum_eq : (∑ z ∈ s, if u ≠ v ∧ u ≠ z ∧ v ≠ z then f u v z else 0) =
            ∑ z ∈ s, if u ≠ z ∧ v ≠ z then f u v z else 0 := by
          apply Finset.sum_congr rfl; intro z _
          simp [huv]
        rw [hsum_eq, ← Finset.sum_filter]
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      · apply Finset.sum_eq_zero; intro z _
        split_ifs with hcond
        · exact absurd hcond.1 huv
        · rfl
    rw [Finset.sum_congr rfl hstep1, ← Finset.sum_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    tauto
  have hcyc : ∀ g : ι → ι → ι → ℝ,
      (∑ q ∈ T3, g q.1.1 q.1.2 q.2) = ∑ q ∈ T3, g q.1.2 q.2 q.1.1 := by
    intro g
    refine Finset.sum_bij (fun q _ => ((q.2, q.1.1), q.1.2)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [T3, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨⟨hq.1.2, hq.1.1.1⟩, hq.1.1.2⟩, Ne.symm hq.2.2.1, Ne.symm hq.2.2.2, hq.2.1⟩
    · intro q₁ _ q₂ _ heq
      rcases q₁ with ⟨⟨a₁, b₁⟩, c₁⟩
      rcases q₂ with ⟨⟨a₂, b₂⟩, c₂⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
      rfl
    · intro q hq
      simp only [T3, Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨((q.1.2, q.2), q.1.1), ?_, rfl⟩
      simp only [T3, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨hq.1.1.2, hq.1.2⟩, hq.1.1.1⟩, hq.2.2.2, Ne.symm hq.2.1, Ne.symm hq.2.2.1⟩
    · intro _ _; rfl
  rw [htoT3]
  set I : ℝ := ∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.1.1 q.1.2 q.2
  have h1 : I = ∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.1.2 q.2 q.1.1 := by
    dsimp only [I]
    rw [hcyc (fun a b c => w a * w b * w c * S a b c)]
    apply Finset.sum_congr rfl; intro q _; ring
  have h2 : I = ∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.2 q.1.1 q.1.2 := by
    rw [h1, hcyc (fun a b c => w a * w b * w c * S b c a)]
    apply Finset.sum_congr rfl; intro q _; ring
  have h3I : 3 * I =
      ∑ q ∈ T3, (w q.1.1 * w q.1.2 * w q.2) * (S q.1.1 q.1.2 q.2 + S q.1.2 q.2 q.1.1 + S q.2 q.1.1 q.1.2) := by
    calc
      3 * I = I + I + I := by ring
      _ = (∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.1.1 q.1.2 q.2) +
          (∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.1.2 q.2 q.1.1) +
          (∑ q ∈ T3, w q.1.1 * w q.1.2 * w q.2 * S q.2 q.1.1 q.1.2) := by rw [← h1, ← h2]
      _ = ∑ q ∈ T3, (w q.1.1 * w q.1.2 * w q.2) *
            (S q.1.1 q.1.2 q.2 + S q.1.2 q.2 q.1.1 + S q.2 q.1.1 q.1.2) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro q _; ring
  have hnonpos : 3 * I ≤ 0 := by
    rw [h3I]
    apply Finset.sum_nonpos
    intro q hq
    simp only [T3, Finset.mem_filter, Finset.mem_product] at hq
    have hwprod : 0 ≤ w q.1.1 * w q.1.2 * w q.2 :=
      mul_nonneg (mul_nonneg (hw _ hq.1.1.1) (hw _ hq.1.1.2)) (hw _ hq.1.2)
    exact mul_nonpos_of_nonneg_of_nonpos hwprod
      (hS _ hq.1.1.1 _ hq.1.1.2 _ hq.1.2 hq.2.1 hq.2.2.1 hq.2.2.2)
  linarith

theorem spherePackingDensity4D_le_of_joint_ineq (r₀ U : ℝ) (hr₀ : 0 < r₀) (hU : 0 ≤ U)
    (hper_ineq : ∀ (L : ℝ) (T : Finset R4), IsCubicPeriodicPacking L r₀ T →
      (T.card : ℝ) * ballVol4 (r₀ / 2) / L ^ 4 ≤ U) :
    spherePackingDensity4D ≤ ENNReal.ofReal U :=
  periodic_implies_spherePackingDensity4D_le r₀ U hr₀ hU hper_ineq

end SpherePacking4DC36a

end

import OMAStatements.S_arxiv_2311_00075
import Mathlib

/-!
Disproof of Conjecture 1.1 of arXiv:2311.00075 (the N_dom part), at d = 7, n = 12.

The witness `G0` is K_{6,6} plus a perfect matching inside each side; its complement is two
disjoint octahedra K_{2,2,2}, so it has no K_5 component in its complement. Every set meeting
both sides is connected and dominating, so N_dom(G0) ≥ 63 * 63 = 3969.

A 7-regular graph M on 12 vertices of the conjectured form has complement K_5 ⊔ H with |H| = 7
(the case of two K_5 blocks and |H| = 2 is impossible, since a vertex of H would have M-degree
at least 10). So M is the join of an independent 5-set with a 2-regular graph on H. A dominating
connected set either meets both parts (3937 sets), or is the whole 5-set, or lies inside H; in
the last case connectivity gives at least |T| - 1 inner edges, so at most 2 vertices of H \ T
have a neighbour in T, hence |T| ≥ 5 (29 sets). So N_dom(M) ≤ 3967 < 3969, and the N_dom
maximizer among 7-regular graphs of order 12 is not of the conjectured form.
-/

namespace OMA.P_arxiv_2311_00075

open OMA.S_arxiv_2311_00075 Classical Finset

/-- K_{6,6} plus a perfect matching inside each side. -/
def G0 : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ (u.val / 6 ≠ v.val / 6 ∨ u.val / 2 = v.val / 2)
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.elim (fun h => Or.inl (Ne.symm h)) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

theorem G0_adj_of (u v : Fin 12) (h : u.val / 6 ≠ v.val / 6) : G0.Adj u v :=
  ⟨fun e => h (by rw [e]), Or.inl h⟩

theorem G0_reg : G0.IsRegularOfDegree 7 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have key : ∀ v : Fin 12, (univ.filter (fun u : Fin 12 =>
      v ≠ u ∧ (v.val / 6 ≠ u.val / 6 ∨ v.val / 2 = u.val / 2))).card = 7 := by decide
  have e : univ.filter (G0.Adj v) = univ.filter (fun u : Fin 12 =>
      v ≠ u ∧ (v.val / 6 ≠ u.val / 6 ∨ v.val / 2 = u.val / 2)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  rw [e]
  exact key v

/-- Sets meeting both `A` and its complement. -/
theorem card_mixed (A : Finset (Fin 12)) :
    (univ.filter (fun S : Finset (Fin 12) => ¬ S ⊆ A ∧ ¬ S ⊆ Aᶜ)).card + 2 ^ A.card
      + 2 ^ Aᶜ.card = 4097 := by
  have hint : A.powerset ∩ Aᶜ.powerset = {∅} := by
    ext S
    simp only [mem_inter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      constructor
      · intro hx
        have := h2 hx
        rw [mem_compl] at this
        exact absurd (h1 hx) this
      · intro hx
        simp at hx
    · rintro rfl
      exact ⟨empty_subset _, empty_subset _⟩
  have hu := card_union_add_card_inter A.powerset Aᶜ.powerset
  rw [hint, card_singleton, card_powerset, card_powerset] at hu
  have hc : univ.filter (fun S : Finset (Fin 12) => ¬ S ⊆ A ∧ ¬ S ⊆ Aᶜ)
      = univ \ (A.powerset ∪ Aᶜ.powerset) := by
    ext S
    simp [not_or]
  rw [hc, card_univ_sdiff, Fintype.card_finset, Fintype.card_fin]
  have hle := card_le_univ (A.powerset ∪ Aᶜ.powerset)
  rw [Fintype.card_finset, Fintype.card_fin] at hle
  omega

theorem G0_lower : 3969 ≤ numConnDom G0 := by
  set A : Finset (Fin 12) := univ.filter (fun v => v.val < 6) with hA
  have hAc : Aᶜ.card = 6 := by rw [hA]; decide
  have hAcard : A.card = 6 := by rw [hA]; decide
  have hmix := card_mixed A
  rw [hAc, hAcard] at hmix
  unfold numConnDom
  calc 3969 = (univ.filter (fun S : Finset (Fin 12) => ¬ S ⊆ A ∧ ¬ S ⊆ Aᶜ)).card := by omega
    _ ≤ _ := by
      apply card_le_card
      intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS ⊢
      obtain ⟨h1, h2⟩ := hS
      obtain ⟨b, hbS, hbA⟩ := not_subset.1 h1
      obtain ⟨a, haS, haA⟩ := not_subset.1 h2
      simp only [hA, mem_compl, mem_filter, mem_univ, true_and, not_not] at hbA haA
      have hab : ∀ x : Fin 12, x.val < 6 → ¬ (b.val < 6) → G0.Adj x b := fun x hx hb =>
        G0_adj_of x b (by omega)
      have hba : ∀ x : Fin 12, ¬ (x.val < 6) → a.val < 6 → G0.Adj x a := fun x hx ha =>
        G0_adj_of x a (by omega)
      refine ⟨?_, ?_⟩
      · -- connected
        have reach : ∀ x (hx : x ∈ S), (G0.induce (S : Set (Fin 12))).Reachable
            ⟨x, hx⟩ ⟨a, haS⟩ := by
          intro x hx
          by_cases hxa : x.val < 6
          · by_cases hxe : x = a
            · subst hxe; rfl
            · have e1 : (G0.induce (S : Set (Fin 12))).Adj ⟨x, hx⟩ ⟨b, hbS⟩ := hab x hxa hbA
              have e2 : (G0.induce (S : Set (Fin 12))).Adj ⟨b, hbS⟩ ⟨a, haS⟩ := hba b hbA haA
              exact e1.reachable.trans e2.reachable
          · have e1 : (G0.induce (S : Set (Fin 12))).Adj ⟨x, hx⟩ ⟨a, haS⟩ := hba x hxa haA
            exact e1.reachable
        rw [IsConnSet, SimpleGraph.connected_iff]
        refine ⟨?_, ⟨⟨a, haS⟩⟩⟩
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        exact (reach x hx).trans (reach y hy).symm
      · -- dominating
        intro v hv
        by_cases hvA : v.val < 6
        · exact ⟨b, hbS, (hab v hvA hbA).symm⟩
        · exact ⟨a, haS, (hba v hvA haA).symm⟩

/-- Edges inside a connected set: the degrees within `S` sum to at least `2|S| - 2`. -/
theorem conn_sum (M : SimpleGraph (Fin 12)) (S : Finset (Fin 12)) (hS : IsConnSet M S) :
    2 * S.card ≤ (∑ x ∈ S, (S.filter (M.Adj x)).card) + 2 := by
  let MS : SimpleGraph (Fin 12) :=
    { Adj := fun u v => M.Adj u v ∧ u ∈ S ∧ v ∈ S
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => M.loopless.irrefl u h.1⟩ }
  have heq : MS.induce (S : Set (Fin 12)) = M.induce (S : Set (Fin 12)) := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, MS]
    exact ⟨fun h => h.1, fun h => ⟨h, hx, hy⟩⟩
  have hconn : (MS.induce (S : Set (Fin 12))).Connected := by
    rw [heq]; exact hS
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have hsupp : MS.support ⊆ (S : Set (Fin 12)) := by
    rintro x ⟨y, hxy⟩
    exact hxy.2.1
  have h2 := SimpleGraph.card_edgeFinset_induce_of_support_subset hsupp
  have h3 := MS.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, MS.degree v = if v ∈ S then (S.filter (M.Adj v)).card else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    split_ifs with hv
    · congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, MS]
      tauto
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ h
      exact hv h.2.1
  simp only [hdeg] at h3
  rw [sum_ite, sum_const_zero, add_zero] at h3
  have hfS : univ.filter (fun v => v ∈ S) = S := by ext; simp
  rw [hfS] at h3
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
    ← SimpleGraph.edgeFinset_card] at h1
  have h4 : (MS.induce (S : Set (Fin 12))).edgeFinset.card = MS.edgeFinset.card := by
    convert h2
  omega

theorem conj_upper (M : SimpleGraph (Fin 12)) (hreg : M.IsRegularOfDegree 7)
    (hform : IsConjForm 12 7 M) : numConnDom M ≤ 3967 := by
  obtain ⟨t, B, H, ht, hH, hB, hBB, hBH, hcov, hadj⟩ := hform
  norm_num at hH hB
  -- M is complete between H and its complement
  have hcross : ∀ u, u ∉ H → ∀ v ∈ H, M.Adj u v := by
    intro u hu v hv
    obtain hu' | ⟨i, hi⟩ := hcov u
    · exact absurd hu' hu
    by_contra hnot
    have hne : u ≠ v := fun e => hu (e ▸ hv)
    have hc : Mᶜ.Adj u v := (SimpleGraph.compl_adj M u v).2 ⟨hne, hnot⟩
    have := ((hadj i u hi v).1 hc).1
    exact Finset.disjoint_left.1 (hBH i) this hv
  -- sizes: 12 = |H| + 5 t
  have hunion : (univ : Finset (Fin 12)) = H ∪ (univ : Finset (Fin t)).biUnion B := by
    ext v
    simp only [mem_univ, mem_union, mem_biUnion, true_and, true_iff]
    exact hcov v
  have hdisj : Disjoint H ((univ : Finset (Fin t)).biUnion B) := by
    rw [disjoint_biUnion_right]
    intro i _
    exact (hBH i).symm
  have hcardB : ((univ : Finset (Fin t)).biUnion B).card = 5 * t := by
    rw [card_biUnion]
    · simp [hB, mul_comm]
    · intro i _ j _ hij
      exact hBB i j hij
  have h12 : H.card + 5 * t = 12 := by
    have := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcardB, card_univ, Fintype.card_fin] at this
    omega
  -- degree facts for vertices of H
  have hdegH : ∀ v ∈ H, (H.filter (M.Adj v)).card + Hᶜ.card = 7 := by
    intro v hv
    have hd := hreg v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at hd
    rw [← card_filter_add_card_filter_not (fun w => w ∈ H)] at hd
    have e1 : (univ.filter (M.Adj v)).filter (fun w => w ∈ H) = H.filter (M.Adj v) := by
      ext w; simp only [mem_filter, mem_univ, true_and]; tauto
    have e2 : (univ.filter (M.Adj v)).filter (fun w => ¬ w ∈ H) = Hᶜ := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_compl]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨(hcross w h v hv).symm, h⟩
    rw [e1, e2] at hd
    exact hd
  have hHcard : H.card = 7 := by
    rcases Nat.lt_or_ge t 2 with h | h
    · omega
    · exfalso
      have hHne : H.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro he
        rw [he, card_empty] at h12
        omega
      obtain ⟨v, hv⟩ := hHne
      have := hdegH v hv
      rw [card_compl, Fintype.card_fin] at this
      omega
  have ht1 : t = 1 := by omega
  subst ht1
  have hHc : Hᶜ.card = 5 := by rw [card_compl, Fintype.card_fin, hHcard]
  -- no M-edges inside the complement of H
  have hin : ∀ u, u ∉ H → ∀ w, w ∉ H → ¬ M.Adj u w := by
    intro u hu w hw huw
    obtain hu' | ⟨i, hi⟩ := hcov u
    · exact hu hu'
    obtain hw' | ⟨j, hj⟩ := hcov w
    · exact hw hw'
    have hij : j = i := Subsingleton.elim _ _
    subst hij
    have hc : Mᶜ.Adj u w := (hadj j u hi w).2 ⟨hj, huw.ne⟩
    exact ((SimpleGraph.compl_adj M u w).1 hc).2 huw
  have hdeg2 : ∀ v ∈ H, (H.filter (M.Adj v)).card = 2 := by
    intro v hv
    have := hdegH v hv
    omega
  -- the bound
  have hmix := card_mixed H
  rw [hHcard, hHc] at hmix
  let F1 := univ.filter (fun S : Finset (Fin 12) => ¬ S ⊆ H ∧ ¬ S ⊆ Hᶜ)
  let F2 := powersetCard 5 H ∪ powersetCard 6 H ∪ powersetCard 7 H
  have hsub : univ.filter (fun S : Finset (Fin 12) => IsConnSet M S ∧ IsDom M S)
      ⊆ F1 ∪ F2 ∪ {Hᶜ} := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨hc, hd⟩ := hS
    by_cases hSH : S ⊆ H
    · -- S inside H: |S| ≥ 5
      have hsum := conn_sum M S hc
      have hsplit : ∀ x ∈ S, (S.filter (M.Adj x)).card
          + ((H \ S).filter (M.Adj x)).card = 2 := by
        intro x hx
        rw [← hdeg2 x (hSH hx), ← card_union_of_disjoint]
        · congr 1
          ext w
          simp only [mem_union, mem_filter, mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hSH h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            by_cases hwS : w ∈ S
            · exact Or.inl ⟨hwS, h2⟩
            · exact Or.inr ⟨⟨h1, hwS⟩, h2⟩
        · rw [disjoint_left]
          intro w h1 h2
          simp only [mem_filter, mem_sdiff] at h1 h2
          exact h2.1.2 h1.1
      have hsum2 : (∑ x ∈ S, (S.filter (M.Adj x)).card)
          + (∑ x ∈ S, ((H \ S).filter (M.Adj x)).card) = 2 * S.card := by
        rw [← sum_add_distrib, sum_congr rfl hsplit, sum_const, smul_eq_mul, mul_comm]
      have hD : H \ S ⊆ S.biUnion (fun x => (H \ S).filter (M.Adj x)) := by
        intro w hw
        have hwS : w ∉ S := (mem_sdiff.1 hw).2
        obtain ⟨u, huS, huw⟩ := hd w hwS
        rw [mem_biUnion]
        exact ⟨u, huS, mem_filter.2 ⟨hw, huw⟩⟩
      have hDc := (card_le_card hD).trans card_biUnion_le
      have hsd : (H \ S).card = 7 - S.card := by rw [card_sdiff_of_subset hSH, hHcard]
      have hSle : S.card ≤ 7 := hHcard ▸ card_le_card hSH
      have h5 : 5 ≤ S.card := by omega
      have hmem : S ∈ F2 := by
        simp only [F2, mem_union, mem_powersetCard]
        have h567 : S.card = 5 ∨ S.card = 6 ∨ S.card = 7 := by omega
        rcases h567 with h | h | h
        · exact Or.inl (Or.inl ⟨hSH, h⟩)
        · exact Or.inl (Or.inr ⟨hSH, h⟩)
        · exact Or.inr ⟨hSH, h⟩
      exact mem_union.2 (Or.inl (mem_union.2 (Or.inr hmem)))
    · by_cases hSc : S ⊆ Hᶜ
      · have : S = Hᶜ := by
          apply le_antisymm hSc
          intro w hw
          by_contra hwS
          obtain ⟨u, huS, huw⟩ := hd w hwS
          exact hin u (mem_compl.1 (hSc huS)) w (mem_compl.1 hw) huw
        rw [this]
        exact mem_union.2 (Or.inr (mem_singleton_self _))
      · exact mem_union.2 (Or.inl (mem_union.2 (Or.inl (by simp [F1, hSH, hSc]))))
  have hF2 : F2.card ≤ 29 := by
    have u1 := card_union_le (powersetCard 5 H ∪ powersetCard 6 H) (powersetCard 7 H)
    have u2 := card_union_le (powersetCard 5 H) (powersetCard 6 H)
    rw [card_powersetCard, card_powersetCard, hHcard] at u2
    rw [card_powersetCard, hHcard] at u1
    have c5 : Nat.choose 7 5 = 21 := by decide
    have c6 : Nat.choose 7 6 = 7 := by decide
    have c7 : Nat.choose 7 7 = 1 := by decide
    simp only [F2]
    omega
  unfold numConnDom
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  rw [card_singleton]
  have : (F1 ∪ F2).card ≤ F1.card + F2.card := card_union_le _ _
  have hF1 : F1.card = 3937 := by simp only [F1]; omega
  omega

theorem not_main : ¬ MaximizersHaveForm 12 7 numConnDom := by
  intro h
  have hb : ∀ G : SimpleGraph (Fin 12), numConnDom G ≤ 4096 := by
    intro G
    unfold numConnDom
    refine (card_filter_le _ _).trans ?_
    rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    norm_num
  obtain ⟨M, hM, hMv⟩ := Nat.findGreatest_spec (P := fun k => ∃ G : SimpleGraph (Fin 12),
    G.IsRegularOfDegree 7 ∧ numConnDom G = k) (hb G0) ⟨G0, G0_reg, rfl⟩
  have hall : ∀ G' : SimpleGraph (Fin 12), G'.IsRegularOfDegree 7 →
      numConnDom G' ≤ numConnDom M := by
    intro G' hG'
    rw [hMv]
    exact Nat.le_findGreatest (hb G') ⟨G', hG', rfl⟩
  have hform := h M hM hall
  have h1 := conj_upper M hM hform
  have h2 := hall G0 G0_reg
  have h3 := G0_lower
  omega

end OMA.P_arxiv_2311_00075

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_00075.main) := by
  intro h
  exact OMA.P_arxiv_2311_00075.not_main (h 7 12 (by norm_num) (by norm_num)).2.2

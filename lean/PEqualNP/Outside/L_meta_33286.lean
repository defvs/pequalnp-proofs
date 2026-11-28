import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_33286.Grade
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 1089
def AA : Nat := 0xfffffff7ffffbffffffdffffffefffffff7fffefffffff7ffff7ffffffbffffbffffffdffff7ffffffbffff7ffffbffeddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf7bdffdffdf7ff0000000000000000000000000000000000000000000000000000000000000000
def HX : Nat := 0x122508942284844004444828880089051100110421001001089042411042120882110440041001120a22002208420020022084200200208000000000000000000000000000000000000000000000000000000000000000000
def HY : Nat := 0x100000008000040000002000000100000008000100000008000080000004000040000002000080000004000080000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st (Nat.sub z a.c) (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun h => (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ n) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v))
  (mid f m g e (Nat.pred n) z v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(255, 267), (267, 273), (273, 285), (285, 297), (297, 302), (302, 307), (307, 313), (313, 317), (317, 329), (329, 341), (341, 346), (346, 351), (351, 357), (357, 361), (361, 373), (373, 377), (377, 381), (381, 383), (383, 389), (389, 392), (392, 396), (396, 408), (408, 414), (414, 426), (426, 430), (430, 436), (436, 440), (440, 445), (445, 451), (451, 455), (455, 461), (461, 464), (464, 469), (469, 474), (474, 480), (480, 484), (484, 490), (490, 493), (493, 498), (498, 504), (504, 507), (507, 511), (511, 516), (516, 528), (528, 540), (540, 545), (545, 550), (550, 556), (556, 560), (560, 572), (572, 576), (576, 580), (580, 582), (582, 588), (588, 591), (591, 595), (595, 607), (607, 611), (611, 615), (615, 617), (617, 623), (623, 626), (626, 630), (630, 634), (634, 638), (638, 650), (650, 654), (654, 659), (659, 662), (662, 667), (667, 669), (669, 673), (673, 678), (678, 680), (680, 683), (683, 687), (687, 692), (692, 694), (694, 697), (697, 701), (701, 704)]
def segsY : List (ℕ × ℕ) := [(704, 718), (718, 739), (739, 758), (758, 787), (787, 805), (805, 834), (834, 854), (854, 883), (883, 903), (903, 932), (932, 951), (951, 980), (980, 1009), (1009, 1038), (1038, 1059), (1059, 1088)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + b j < k →
  ¬ Sol Z0 (P.getD j 0) (T &&& P.getD j 0) q (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.const p1 p2 p3
  have hqb : ¬ q + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.im hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - fl a j
  have hcl' : Cl P T k b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_one ha hs.rep.1 j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.kill (X.hP j hj).1 (wa.cst hj hkill) hsol)
      have : fl a j = 1 := by simp [fl, hkill]
      omega
    · refine hcl j hj (q + 1) ?_ (hb.im (X.hP j hj).1 hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill]
      omega
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [fl_pk wa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st (Nat.sub z w.c) (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) (z - a.c) else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_33286.Grade.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_33286.Grade.X → L_meta_33286.Grade.X → Bool) → List L_meta_33286.Grade.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_33286.Grade.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; tauto
      · ext z; simp only [Finset.mem_insert]; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma Min.Z {m T k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) : Min Z0 m T k t S := ⟨h.1.rel fun d a b _ => al0 d a b, h.2⟩
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_33286.Grade.X → L_meta_33286.Grade.X → Bool) → List L_meta_33286.Grade.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_33286.Grade.X.s e))
end sound
def rawP : List ℕ := [0xfffffff00000fffff0000000000000020100200000202004000404008400940100180000000040080002004401002140180008080108012802003080128020030a00d5555555555555555555555555555555555555555555555555555555555555554108954b042268412552c2092a9610494cb0425608494ab0424d0224a35821268092499c111755bddbb821257ffff829600200080103038000003010700006020e000e03de000ffe00600180e03c0c0701ee038003effe0c041c001c07bc001ffdc07bc001ffdf7ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0x1ffffffe000000000000000000000000000007ffffff80000fffffff7fffe00000000001000401806500460010022008c200440118c501813813002002800c9014006481d5008a582304008804318a0304704618a030470462c12999999999999999999999999999999999999999999999999999999999999999982111a140844b082498504124c28f8bfe94084a410908d408496044845a0424b2aef2ee8222a55dd5dd3ffff04225042801800601c0378000003801700007002e0000ef81effe00007003c00ef81e0077c0ef80003e000e005c0001df03dffc001df03dffc001f000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0x1ffffffe00000000000000000000000000000001ffffffe00000fffffff000007ffffffbfffe0000000000000000000002800a002a900041c7076a800858ed50010d1965010e10e0600019140000c8a000086243c010e1daa0022a32ca022c22c32ca0234234308f1fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe01fe00fbddc811088c1008e2048047102201270110938bc3eee110918571f71c8848c2acfaccdffff0106111842490844981021c007001d7800000383b7c0000076f800000efbc0000000f0003dbe0001edf0000efbbff80000edf000001df780000001df780000001f7ffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0x3ffffffc000000000000000000000000fffffff7ffff00000000000000000000000000000000080006928000000881100000011044608826000000240240a449000000029ac89280001100044088c1108c00000088088230c409809800241fffe0001fffe0001fffe0001fffe0001fffe0001fffe0001fffe0001fffe0000421e026210f0204f0099f27fe4c4123826211c02120f06211e0579e79f3ffff830430f0444c060861e0848e1088e084cc00076bc000000003b80000000076faeeffe00000000000f76f80000001edf77de00000000000edf5ddffc00000000001df7bdffdffc0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0x7ffffff80000000000000000001ffffffeffffe0000000000000000000000000000000000000000000011a4a000000000110222230442600000004800000048048148925359125000000000002200088113022130230c41301300000012012000481fffffffe00000001fffffffe00000001fffffffe00000001fffffffe0000000083e003841f003e8ffce10478070823c03841e00be3cff87ffff18107e0108f00c083f00887018107e0108f0210f01070ddaf0000000000003bbb7d777ff00000000000000000000f76fbdbeefbc000000000000000000edf5ddffddf7bdffdffc000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0x7ffffffbffffffdffffffeffffc000000000000000000000000000000000000000000000000000000001934c4d31024621e000000000380000000700000007007018edc62619c63130ce311843c060f00000001c0000001c01c0000001c01c000701fffffffffffffffe0000000000000001fffffffffffffffe0000000000000000fc000c07e0003f0fff01f87ff80fc3ffc07fffec03f00041e00601f80020f00300fc0010f80601f80020f0041f002180ddaf76bdd7b7bbff8000000000000000000000000000000f76fbdbeefbdedf77deefbbffbeffe00000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0x1ffffffefffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000201080422c0846004444c088c008981118011862180180000000000000000000000004000100000000200000002002000000020020000801fffffffffffffffffffffffffffffffe00000000000000000000000000000000fffff007ffffbff00001ff80000ffc00007e000ffc00007e0007fe00003f0003ff00001f0007fe00003f0007e0003e00ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffe00000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := 0xfffffff7ffffbffffffdffffffefffffff7fffefffffff7ffff7ffffffbffffbffffffdffff7ffffffbffff7ffffbffeddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf7bdffdffdf7ffffffffffffffffffffffffffffffeeeefffffffefffefffaffffeeeeeeeeaa00
def kz (Z : ℕ) : ℕ := ((List.range 8).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else x) 0) ||| (if Z.testBit 13 then 0x1253396affffffffffffffffffff275266afffff53519cafffffaca8cb97fffffffffffe222aab24b3344249fffffffffeb7fadffeb4d7fffc7fcaaefffff955dffffffd73713fffceffff759b7ffbacdbfffeda4d3ffff2abbffffffae6ca7fffffae6c67ffffb13cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33 else 0)
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 71
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_33286.Grade.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_33286.Grade.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 15) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (Nat.le_of_ble_eq_true h.1.2) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp [] e.1 e.2) (hb : ∀ e ∈ B, Imp [] e.1 e.2) : ∀ e ∈ A ++ B, Imp [] e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
noncomputable def okS (T : List (ℕ × ℕ)) (Z K : ℕ) (p : ℕ × ℕ × ℕ) : Bool := !chk [] (pr T Z) Z K p.1 p.2.1 p.2.2
def selT (M : List (ℕ × ℕ × ℕ)) (t : ℕ) : List (ℕ × ℕ) := (M.filter (fun p => Nat.beq p.1 t)).map Prod.snd
def okP (T : List (ℕ × ℕ)) (Z L : ℕ) (M : List (ℕ × ℕ × ℕ)) : Bool := pOk Z (pr T Z) && Nat.ble L 15 && (List.range L).all (fun t => mFull (selT M t))
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (M : List (ℕ × ℕ × ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2) (hp : okP T Z L M = true) (h : M.all (okS T Z (L - 1)) = true) : Imp [] Z L := by
  simp only [okP, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hp
  refine imp_of (Or.inl rfl) hp.1.1 (Nat.le_of_ble_eq_true hp.1.2) (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inr fun t ht => ⟨selT M t, hp.2 t ht, fun p hq => ?_⟩)
  simp only [selT, List.mem_map, List.mem_filter] at hq
  obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hq
  have h1 := List.all_eq_true.1 h q hq1
  have h2 : q.1 = t := Nat.eq_of_beq_eq_true hq2
  simp only [okS, Bool.not_eq_true'] at h1
  rw [← h2]; exact h1
lemma appS {T : List (ℕ × ℕ)} {Z K : ℕ} {A B : List (ℕ × ℕ × ℕ)} (ha : A.all (okS T Z K) = true) (hb : B.all (okS T Z K) = true) : (A ++ B).all (okS T Z K) = true := by
  rw [List.all_append, ha, hb]; rfl
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 0 && x 4) || (x 0 && x 5) || (x 0 && x 6) || (x 0 && x 7) || (x 1 && x 4) || (x 1 && x 5) || (x 1 && x 7) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 5) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 0 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 5 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0) ||| (rawP.getD 6 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
inductive Steps (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {S} : T ∈ S → Steps m T 0 0 S
  | un {q u S a} : a ∈ S → Steps m T q u (insert (a ^^^ m) S) → Steps m T (q+1) (u+1) S
  | bi {q u S d a b} : a ∈ S → b ∈ S → Steps m T q u (insert (op d a b) S) → Steps m T (q+1) u S

lemma Steps.widen {m T q u S} (h : Steps m T q u S) :
    ∀ {S'}, S ⊆ S' → Steps m T q u S' := by
  induction h with
  | done h => intro _ hs; exact .done (hs h)
  | un ha _ ih => intro _ hs; exact .un (hs ha) (ih (Set.insert_subset_insert hs))
  | bi ha hb _ ih => intro _ hs; exact .bi (hs ha) (hs hb) (ih (Set.insert_subset_insert hs))

lemma Steps.liveCount {m T q u S} (h : Steps m T q u S) :
    ∃ k t, ∃ S0 : Finset ℕ, k ≤ q ∧ t ≤ u ∧ u + k ≤ q + t ∧
      (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T k t S0 := by
  induction h with
  | @done S h => exact ⟨0, 0, {T}, le_rfl, le_rfl, le_rfl, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k+1, t+1, insert a (S1.erase (a ^^^ m)), by omega, by omega, by omega, ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1,h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k,t,S1,hk,ht,hc,hs,hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).elim (fun e => e ▸ ha) id,hl⟩
      refine ⟨k+1,t,insert a (insert b (S1.erase (op d a b))),by omega,by omega,by omega,?_,.bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1,h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k,t,S1,by omega,by omega,by omega,fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)),hl⟩

section countProjection
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.stepIm {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) (u+1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.stepIm {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S')
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) (q+1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.widen (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.stepKill {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.stepKill {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Steps n (T &&& n) q u (C n (Im n S'))) : Steps n (T &&& n) q u (C n (Im n S)) :=
  hs.widen (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)

lemma Min.projectCount (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q u, u ≤ t ∧ q + (S.filter (Cst n)).card + t ≤ k + u ∧ Steps n (T &&& n) q u (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, 0, le_rfl, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q,u,by omega,?_,hu.stepKill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q+1,u+1,by omega,?_,hu.stepIm hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q,u,hu',hq,hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q,u,hu',?_,hu.stepKill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q,u,hu',?_,hu.stepKill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q+1,u,hu',?_,hu.stepIm hs⟩
        rw [ite_eq_right hcb]; omega
end countProjection
lemma minimumInputLive {Z q : ℕ}
    (h0 : tz Z ≠ 0) (h1 : tz Z ≠ mz Z)
    (hs : Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ [] Z))) :
    ∃ k ≤ q, ∃ t, ∃ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] Z ∧
      Live Z0 (mz Z) (tz Z) k t S ∧
      ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := by
  classical
  have hex : ∃ j, Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) := ⟨q,hs⟩
  obtain ⟨k,hk,t,S,hS,hl⟩ := (Nat.find_spec hex).live
  have heq := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)) :=
    fun j hj => Nat.find_min hex (by omega)
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ [] Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S :=
    ⟨hl,fun j hj h => lower j hj (h.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w,_,rfl⟩ | h
    · rw [Nat.and_assoc,Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  obtain ⟨hz,ho⟩ := hm.proper hT h0 h1 hbd
  refine ⟨k, hk.trans (Nat.find_min' hex hs),t,S,?_,hl,lower⟩
  intro x hx
  rcases hS hx with h | h
  · exact h
  · simp at h; rcases h with rfl | rfl
    · exact absurd hx hz
    · exact absurd hx ho
namespace BinarySearch
noncomputable section core
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
end core
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ j < P.length, ∀ q u, u ≤ t → q + b j + t < k + u →
    ¬ Steps (P.getD j 0) (T &&& P.getD j 0) q u (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q,u,hu,hq,hs⟩ := hm.projectCount p1 p2 p3
  have hqb : ¬ q + b j + t < k + u := fun h => hc j hj q u hu h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q u hu ?_ (hb.stepKill (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q+1) u hu ?_ (hb.stepIm hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  let b' : ℕ → ℕ := b
  have hcl' : Cl P T k t b' S' := by
    intro j hj q u hu hq hsol
    by_cases hkill : a.c.testBit (5*j) = true
    · exact hcl j hj q u (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepKill (X.hP j hj).1 (wa.cst hj hkill) hsol)
    · exact hcl j hj (q+1) (u+1) (by omega) (by dsimp [b'] at hq; omega)
        (hb.stepIm (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    rw [pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_one ha hs.rep.1 j; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      simp only [b'] at q2 ⊢
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_33286.Grade.X → L_meta_33286.Grade.X → Bool) → List L_meta_33286.Grade.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn hSe hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_33286.Grade.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_33286.Grade.X → L_meta_33286.Grade.X → Bool) → List L_meta_33286.Grade.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_33286.Grade.X.s e))
end sound
noncomputable section
end
noncomputable section
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_33286.Grade.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_33286.Grade.X.s e)) hpb
end sound
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma rejectMinimum {Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hp : pOk Z Q = true) (hL : L ≤ 15) (hk : k < L)
    (hI : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u → ¬ Steps (mz e.1) (tz e.1) q u (C (mz e.1) (WZ [] e.1))) (hSW : (S : Set ℕ) ⊆ WZ [] Z)
    (hl : Live Z0 (mz Z) (tz Z) k t S)
    (lower : ∀ j < k, ¬ Sol Z0 (mz Z) (tz Z) j (C (mz Z) (WZ [] Z)))
    (M : List (ℕ × ℕ)) (hMf : mFull M = true)
    (hchk : ∀ p ∈ M, chk [] Q Z (L-1) t p.1 p.2 = false) : False := by
  classical
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0,hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz,nl,Nat.and_assoc,Nat.and_self]
  have hE6 : ∀ e ∈ ([] : List (ℕ × ℕ)), e ∈ six := by simp
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl,fun j hj hs => lower j hj (hs.mono le_rfl (C_mono hSW))⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    obtain ⟨w,_,rfl⟩ := hSW hx
    rw [Nat.and_assoc,Nat.and_self]
  obtain ⟨h0,h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q u, u ≤ t → q < e.2 + u →
      ¬ Steps (mz e.1) (tz Z &&& mz e.1) q u (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q u hu hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q u hu hq (hs.widen (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  have hpw : pwr [] Z = 0 ∨ pwr [] Z ∈ S := Or.inl rfl
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL [])
  set v := (avl (PZ Q) (mz Z) (rawL [])).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL [])) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ [] Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ [] Z := ⟨x, hx, rfl⟩
    change 3 = RZ [] Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - t - (Q.getD j (0, L - 1 - t)).2) S := by
    intro j hj q u hu hq
    obtain ⟨e1,e2⟩ := hPget j hj
    have memj : j < Q.length := by simpa [PZ] using hj
    have eqj : Q.getD j (0,L-1-t) = Q.getD j (0,L-1) := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem memj]
    change q + (L-1-t-(Q.getD j (0,L-1-t)).2) + t < L-1+u at hq
    rw [eqj] at hq
    rw [e1]
    exact hno _ e2 q u hu (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr [] Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - t - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R [] Z) (RZ_R2 [] Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine lower q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx

end BinarySearch
lemma Steps.signCount {m T q u S} (h : Steps m T q u S) : u ≤ q := by
  induction h <;> omega

def gradedRow (t : ℕ) (e : ℕ × ℕ) : ℕ × ℕ := (e.1,e.2+1-t)
def HasGrade (t : ℕ) (g : ℕ × ℕ) : Prop :=
  ∀ q u, u ≤ t → q < g.2 + u → ¬ Steps (mz g.1) (tz g.1) q u (C (mz g.1) (WZ [] g.1))

lemma gradeFromFloor {z h t : ℕ} (floor : Imp [] z h) (h0 : tz z ≠ 0) (h1 : tz z ≠ mz z)
    (no : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ WZ [] z → Live Z0 (mz z) (tz z) h t S → False) :
    HasGrade t (gradedRow t (z,h)) := by
  intro q u hu hq steps
  change q < h+1-t+u at hq
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at steps
  have huq := steps.signCount
  by_cases cap : t ≤ h+1
  · obtain ⟨k,v,S,hk,hv,count,hS,hl⟩ := steps.liveCount
    have hlow : h ≤ k := by
      by_contra short
      exact floor k (by omega) (hl.sol.mono le_rfl hS)
    have ek : k = h := by omega
    have ev : v = t := by omega
    subst k v
    have hm : Min Z0 (mz z) (tz z) h t S := by
      refine ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl ?_)⟩
      rintro x (hx | hx)
      · exact hS hx
      · exact Or.inr hx
    have hbd : ∀ x ∈ S, x &&& mz z = x := by
      intro x hx
      rcases hS hx with ⟨w,_,rfl⟩ | c
      · rw [Nat.and_assoc,Nat.and_self]
      · simp at c; rcases c with rfl | rfl <;> simp
    obtain ⟨ha,hb⟩ := hm.proper (by simp only [tz,nl,Nat.and_assoc,Nat.and_self]) h0 h1 hbd
    apply no S _ hl
    intro x hx
    rcases hS hx with h | c
    · exact h
    · simp at c; rcases c with rfl | rfl
      · exact absurd hx ha
      · exact absurd hx hb
  · omega

noncomputable def gradeTest (t : ℕ) (before : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  let Q := pr (before.map (gradedRow t)) e.1
  pOk e.1 Q && (e.2+1 ≤ 15) &&
    (e.2 < t || !BinarySearch.chk [] Q e.1 e.2 t FF 1)

lemma checkedGrade {t : ℕ} {before : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (floor : Imp [] e.1 e.2)
    (prior : ∀ x ∈ before, HasGrade t (gradedRow t x))
    (tested : gradeTest t before e = true) : HasGrade t (gradedRow t e) := by
  rcases e with ⟨z,h⟩
  let Q := pr (before.map (gradedRow t)) z
  change pOk z Q && decide (h+1 ≤ 15) && (decide (h < t) || !BinarySearch.chk [] Q z h t FF 1) = true at tested
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true'] at tested
  obtain ⟨⟨hp,hlim⟩,branch⟩ := tested
  have pn := hp
  simp only [pOk,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at pn
  obtain ⟨⟨p0,p1⟩,_⟩ := pn
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e,Nat.beq_refl] at h; simp at h
  apply gradeFromFloor floor (nb p0) (nb p1)
  intro S sw hl
  have hm : Min Z0 (mz z) (tz z) h t S :=
    ⟨hl,fun j hj hs => floor j hj (hs.mono le_rfl (C_mono sw))⟩
  rcases branch with lt | chk
  · have := hm.size.2; omega
  · refine BinarySearch.rejectMinimum (Q := Q) (L := h+1) hp hlim (by omega) ?_ sw hl floor [(FF,1)] ffull ?_
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact prior y hy
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      simpa using chk

lemma addGrades {t : ℕ} {before group : List (ℕ × ℕ)}
    (lower : ∀ e ∈ group, Imp [] e.1 e.2)
    (prior : ∀ e ∈ before, HasGrade t (gradedRow t e))
    (checks : group.all (gradeTest t before) = true) :
    ∀ e ∈ group, HasGrade t (gradedRow t e) :=
  fun e he => checkedGrade (lower e he) prior (List.all_eq_true.1 checks e he)

lemma joinGrades {t : ℕ} {a b : List (ℕ × ℕ)}
    (h1 : ∀ e ∈ a, HasGrade t (gradedRow t e))
    (h2 : ∀ e ∈ b, HasGrade t (gradedRow t e)) :
    ∀ e ∈ a ++ b, HasGrade t (gradedRow t e) :=
  fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)

lemma gradeWeak {z h t : ℕ} (floor : Imp [] z h) : HasGrade t (z,h-t) := by
  intro q u hu hq st
  change Steps (mz z) (tz z) q u (C (mz z) (WZ [] z)) at st
  change q < h-t+u at hq
  have huq := st.signCount
  obtain ⟨k,v,S,hk,_,_,hS,hl⟩ := st.liveCount
  exact floor k (by omega) (hl.sol.mono le_rfl hS)
lemma consFloor {z l} {R : List (ℕ × ℕ)} (h : Imp [] z l) (tail : ∀ e ∈ R, Imp [] e.1 e.2) :
    ∀ e ∈ (z,l)::R, Imp [] e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
lemma consGrade {z l} {R : List (ℕ × ℕ)} (h : HasGrade 1 (z,l)) (tail : ∀ e ∈ R, HasGrade 1 e) :
    ∀ e ∈ (z,l)::R, HasGrade 1 e := by
  intro e he
  rcases List.mem_cons.mp he with rfl | ht
  · exact h
  · exact tail _ ht
def P5 : List (ℕ × ℕ) := []
def G5 : List (ℕ × ℕ) := []
lemma P5ok : ∀ e ∈ P5, Imp [] e.1 e.2 := by simp [P5]
lemma G5ok : ∀ e ∈ G5, HasGrade 1 e := by simp [G5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_7 : Imp [] 7 7 :=
  imp_okE (e := (7,7)) (Q := pr P5 7) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_7 : HasGrade 1 (7,7) :=
  checkedGrade (before := G5) (e := (7,7)) p_7
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_13 : Imp [] 13 8 :=
  imp_okE (e := (13,8)) (Q := pr P5 13) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_13 : HasGrade 1 (13,8) :=
  checkedGrade (before := G5) (e := (13,8)) p_13
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_14 : Imp [] 14 8 :=
  imp_okE (e := (14,8)) (Q := pr P5 14) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_14 : HasGrade 1 (14,8) :=
  checkedGrade (before := G5) (e := (14,8)) p_14
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_21 : Imp [] 21 7 :=
  imp_okE (e := (21,7)) (Q := pr P5 21) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_21 : HasGrade 1 (21,7) :=
  checkedGrade (before := G5) (e := (21,7)) p_21
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_22 : Imp [] 22 7 :=
  imp_okE (e := (22,7)) (Q := pr P5 22) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_22 : HasGrade 1 (22,7) :=
  checkedGrade (before := G5) (e := (22,7)) p_22
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_28 : Imp [] 28 7 :=
  imp_okE (e := (28,7)) (Q := pr P5 28) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_28 : HasGrade 1 (28,7) :=
  checkedGrade (before := G5) (e := (28,7)) p_28
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_37 : Imp [] 37 7 :=
  imp_okE (e := (37,7)) (Q := pr P5 37) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_37 : HasGrade 1 (37,7) :=
  checkedGrade (before := G5) (e := (37,7)) p_37
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_38 : Imp [] 38 7 :=
  imp_okE (e := (38,7)) (Q := pr P5 38) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_38 : HasGrade 1 (38,7) :=
  checkedGrade (before := G5) (e := (38,7)) p_38
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_44 : Imp [] 44 7 :=
  imp_okE (e := (44,7)) (Q := pr P5 44) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_44 : HasGrade 1 (44,7) :=
  checkedGrade (before := G5) (e := (44,7)) p_44
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_52 : Imp [] 52 7 :=
  imp_okE (e := (52,7)) (Q := pr P5 52) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_52 : HasGrade 1 (52,7) :=
  checkedGrade (before := G5) (e := (52,7)) p_52
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_69 : Imp [] 69 7 :=
  imp_okE (e := (69,7)) (Q := pr P5 69) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_69 : HasGrade 1 (69,7) :=
  checkedGrade (before := G5) (e := (69,7)) p_69
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_70 : Imp [] 70 8 :=
  imp_okE (e := (70,8)) (Q := pr P5 70) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_70 : HasGrade 1 (70,8) :=
  checkedGrade (before := G5) (e := (70,8)) p_70
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_76 : Imp [] 76 8 :=
  imp_okE (e := (76,8)) (Q := pr P5 76) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_76 : HasGrade 1 (76,8) :=
  checkedGrade (before := G5) (e := (76,8)) p_76
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_84 : Imp [] 84 7 :=
  imp_okE (e := (84,7)) (Q := pr P5 84) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_84 : HasGrade 1 (84,7) :=
  checkedGrade (before := G5) (e := (84,7)) p_84
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)













set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_100 : Imp [] 100 7 :=
  imp_okE (e := (100,7)) (Q := pr P5 100) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_100 : HasGrade 1 (100,7) :=
  checkedGrade (before := G5) (e := (100,7)) p_100
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)













set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_133 : Imp [] 133 6 :=
  imp_okE (e := (133,6)) (Q := pr P5 133) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_133 : HasGrade 1 (133,6) :=
  checkedGrade (before := G5) (e := (133,6)) p_133
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_134 : Imp [] 134 8 :=
  imp_okE (e := (134,8)) (Q := pr P5 134) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_134 : HasGrade 1 (134,8) :=
  checkedGrade (before := G5) (e := (134,8)) p_134
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_140 : Imp [] 140 7 :=
  imp_okE (e := (140,7)) (Q := pr P5 140) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_140 : HasGrade 1 (140,7) :=
  checkedGrade (before := G5) (e := (140,7)) p_140
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_148 : Imp [] 148 7 :=
  imp_okE (e := (148,7)) (Q := pr P5 148) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_148 : HasGrade 1 (148,7) :=
  checkedGrade (before := G5) (e := (148,7)) p_148
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)













set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_164 : Imp [] 164 7 :=
  imp_okE (e := (164,7)) (Q := pr P5 164) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_164 : HasGrade 1 (164,7) :=
  checkedGrade (before := G5) (e := (164,7)) p_164
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)

















set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_196 : Imp [] 196 7 :=
  imp_okE (e := (196,7)) (Q := pr P5 196) (Or.inl rfl) (by decide +kernel)
    (fun e he => P5ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_196 : HasGrade 1 (196,7) :=
  checkedGrade (before := G5) (e := (196,7)) p_196
    (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)













def P3 : List (ℕ × ℕ) := [(7, 7), (13, 8), (14, 8), (21, 7), (22, 7), (28, 7), (37, 7), (38, 7), (44, 7), (52, 7), (69, 7), (70, 8), (76, 8), (84, 7), (100, 7), (133, 6), (134, 8), (140, 7), (148, 7), (164, 7), (196, 7)] ++ P5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P3ok : ∀ e ∈ P3, Imp [] e.1 e.2 := consFloor p_7 (consFloor p_13 (consFloor p_14 (consFloor p_21 (consFloor p_22 (consFloor p_28 (consFloor p_37 (consFloor p_38 (consFloor p_44 (consFloor p_52 (consFloor p_69 (consFloor p_70 (consFloor p_76 (consFloor p_84 (consFloor p_100 (consFloor p_133 (consFloor p_134 (consFloor p_140 (consFloor p_148 (consFloor p_164 (consFloor p_196 (P5ok)))))))))))))))))))))
def G3 : List (ℕ × ℕ) := [(7, 7), (13, 8), (14, 8), (21, 7), (22, 7), (28, 7), (37, 7), (38, 7), (44, 7), (52, 7), (69, 7), (70, 8), (76, 8), (84, 7), (100, 7), (133, 6), (134, 8), (140, 7), (148, 7), (164, 7), (196, 7)] ++ G5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G3ok : ∀ e ∈ G3, HasGrade 1 e := consGrade g_7 (consGrade g_13 (consGrade g_14 (consGrade g_21 (consGrade g_22 (consGrade g_28 (consGrade g_37 (consGrade g_38 (consGrade g_44 (consGrade g_52 (consGrade g_69 (consGrade g_70 (consGrade g_76 (consGrade g_84 (consGrade g_100 (consGrade g_133 (consGrade g_134 (consGrade g_140 (consGrade g_148 (consGrade g_164 (consGrade g_196 (G5ok)))))))))))))))))))))





set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_5 : Imp [] 5 10 :=
  imp_okE (e := (5,10)) (Q := pr P3 5) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_5 : HasGrade 1 (5,10) :=
  checkedGrade (before := G3) (e := (5,10)) p_5
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_6 : Imp [] 6 10 :=
  imp_okE (e := (6,10)) (Q := pr P3 6) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_6 : HasGrade 1 (6,10) :=
  checkedGrade (before := G3) (e := (6,10)) p_6
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_12 : Imp [] 12 10 :=
  imp_okE (e := (12,10)) (Q := pr P3 12) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_12 : HasGrade 1 (12,10) :=
  checkedGrade (before := G3) (e := (12,10)) p_12
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)









set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_20 : Imp [] 20 10 :=
  imp_okE (e := (20,10)) (Q := pr P3 20) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_20 : HasGrade 1 (20,10) :=
  checkedGrade (before := G3) (e := (20,10)) p_20
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)













set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_36 : Imp [] 36 10 :=
  imp_okE (e := (36,10)) (Q := pr P3 36) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_36 : HasGrade 1 (36,10) :=
  checkedGrade (before := G3) (e := (36,10)) p_36
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)

















set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_68 : Imp [] 68 10 :=
  imp_okE (e := (68,10)) (Q := pr P3 68) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_68 : HasGrade 1 (68,10) :=
  checkedGrade (before := G3) (e := (68,10)) p_68
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)





















set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p_132 : Imp [] 132 10 :=
  imp_okE (e := (132,10)) (Q := pr P3 132) (Or.inl rfl) (by decide +kernel)
    (fun e he => P3ok e (List.mem_of_mem_filter he))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma g_132 : HasGrade 1 (132,10) :=
  checkedGrade (before := G3) (e := (132,10)) p_132
    (fun e he => by simpa [gradedRow] using G3ok e he) (by decide +kernel)

















def P2 : List (ℕ × ℕ) := [(5, 10), (6, 10), (12, 10), (20, 10), (36, 10), (68, 10), (132, 10)] ++ P3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma P2ok : ∀ e ∈ P2, Imp [] e.1 e.2 := consFloor p_5 (consFloor p_6 (consFloor p_12 (consFloor p_20 (consFloor p_36 (consFloor p_68 (consFloor p_132 (P3ok)))))))
def G2 : List (ℕ × ℕ) := [(5, 10), (6, 10), (12, 10), (20, 10), (36, 10), (68, 10), (132, 10)] ++ G3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma G2ok : ∀ e ∈ G2, HasGrade 1 e := consGrade g_5 (consGrade g_6 (consGrade g_12 (consGrade g_20 (consGrade g_36 (consGrade g_68 (consGrade g_132 (G3ok)))))))


set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8199 : Imp [] 8199 5 := imp_okE (e := (8199,5)) (Q := pr P5 8199) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8199 : HasGrade 1 (8199,5) := checkedGrade (before := G5) (e := (8199,5)) px8199 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8213 : Imp [] 8213 6 := imp_okE (e := (8213,6)) (Q := pr P5 8213) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8213 : HasGrade 1 (8213,6) := checkedGrade (before := G5) (e := (8213,6)) px8213 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8229 : Imp [] 8229 6 := imp_okE (e := (8229,6)) (Q := pr P5 8229) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8229 : HasGrade 1 (8229,6) := checkedGrade (before := G5) (e := (8229,6)) px8229 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8244 : Imp [] 8244 6 := imp_okE (e := (8244,6)) (Q := pr P5 8244) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8244 : HasGrade 1 (8244,6) := checkedGrade (before := G5) (e := (8244,6)) px8244 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8261 : Imp [] 8261 6 := imp_okE (e := (8261,6)) (Q := pr P5 8261) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8261 : HasGrade 1 (8261,6) := checkedGrade (before := G5) (e := (8261,6)) px8261 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8262 : Imp [] 8262 5 := imp_okE (e := (8262,5)) (Q := pr P5 8262) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8262 : HasGrade 1 (8262,5) := checkedGrade (before := G5) (e := (8262,5)) px8262 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8276 : Imp [] 8276 6 := imp_okE (e := (8276,6)) (Q := pr P5 8276) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8276 : HasGrade 1 (8276,6) := checkedGrade (before := G5) (e := (8276,6)) px8276 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8292 : Imp [] 8292 6 := imp_okE (e := (8292,6)) (Q := pr P5 8292) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8292 : HasGrade 1 (8292,6) := checkedGrade (before := G5) (e := (8292,6)) px8292 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8325 : Imp [] 8325 6 := imp_okE (e := (8325,6)) (Q := pr P5 8325) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8325 : HasGrade 1 (8325,6) := checkedGrade (before := G5) (e := (8325,6)) px8325 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8340 : Imp [] 8340 6 := imp_okE (e := (8340,6)) (Q := pr P5 8340) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8340 : HasGrade 1 (8340,6) := checkedGrade (before := G5) (e := (8340,6)) px8340 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8356 : Imp [] 8356 6 := imp_okE (e := (8356,6)) (Q := pr P5 8356) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8356 : HasGrade 1 (8356,6) := checkedGrade (before := G5) (e := (8356,6)) px8356 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8388 : Imp [] 8388 6 := imp_okE (e := (8388,6)) (Q := pr P5 8388) (Or.inl rfl) (by decide +kernel) (fun e he => P5ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8388 : HasGrade 1 (8388,6) := checkedGrade (before := G5) (e := (8388,6)) px8388 (fun e he => by simpa [gradedRow] using G5ok e he) (by decide +kernel)
def X2 : List (ℕ × ℕ) := [(8199, 5), (8213, 6), (8229, 6), (8244, 6), (8261, 6), (8262, 5), (8276, 6), (8292, 6), (8325, 6), (8340, 6), (8356, 6), (8388, 6)] ++ P5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma X2ok : ∀ e ∈ X2, Imp [] e.1 e.2 := consFloor px8199 (consFloor px8213 (consFloor px8229 (consFloor px8244 (consFloor px8261 (consFloor px8262 (consFloor px8276 (consFloor px8292 (consFloor px8325 (consFloor px8340 (consFloor px8356 (consFloor px8388 (P5ok))))))))))))
def Y2 : List (ℕ × ℕ) := [(8199, 5), (8213, 6), (8229, 6), (8244, 6), (8261, 6), (8262, 5), (8276, 6), (8292, 6), (8325, 6), (8340, 6), (8356, 6), (8388, 6)] ++ G5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma Y2ok : ∀ e ∈ Y2, HasGrade 1 e := consGrade gx8199 (consGrade gx8213 (consGrade gx8229 (consGrade gx8244 (consGrade gx8261 (consGrade gx8262 (consGrade gx8276 (consGrade gx8292 (consGrade gx8325 (consGrade gx8340 (consGrade gx8356 (consGrade gx8388 (G5ok))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8197 : Imp [] 8197 9 := imp_okE (e := (8197,9)) (Q := pr X2 8197) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8197 : HasGrade 1 (8197,9) := checkedGrade (before := Y2) (e := (8197,9)) px8197 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8198 : Imp [] 8198 6 := imp_okE (e := (8198,6)) (Q := pr X2 8198) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8198 : HasGrade 1 (8198,6) := checkedGrade (before := Y2) (e := (8198,6)) px8198 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8212 : Imp [] 8212 9 := imp_okE (e := (8212,9)) (Q := pr X2 8212) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8212 : HasGrade 1 (8212,9) := checkedGrade (before := Y2) (e := (8212,9)) px8212 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8228 : Imp [] 8228 9 := imp_okE (e := (8228,9)) (Q := pr X2 8228) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8228 : HasGrade 1 (8228,9) := checkedGrade (before := Y2) (e := (8228,9)) px8228 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8260 : Imp [] 8260 9 := imp_okE (e := (8260,9)) (Q := pr X2 8260) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8260 : HasGrade 1 (8260,9) := checkedGrade (before := Y2) (e := (8260,9)) px8260 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8324 : Imp [] 8324 9 := imp_okE (e := (8324,9)) (Q := pr X2 8324) (Or.inl rfl) (by decide +kernel) (fun e he => X2ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8324 : HasGrade 1 (8324,9) := checkedGrade (before := Y2) (e := (8324,9)) px8324 (fun e he => by simpa [gradedRow] using Y2ok e he) (by decide +kernel)
def X1 : List (ℕ × ℕ) := [(8197, 9), (8198, 6), (8212, 9), (8228, 9), (8260, 9), (8324, 9)] ++ X2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma X1ok : ∀ e ∈ X1, Imp [] e.1 e.2 := consFloor px8197 (consFloor px8198 (consFloor px8212 (consFloor px8228 (consFloor px8260 (consFloor px8324 (X2ok))))))
def Y1 : List (ℕ × ℕ) := [(8197, 9), (8198, 6), (8212, 9), (8228, 9), (8260, 9), (8324, 9)] ++ Y2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma Y1ok : ∀ e ∈ Y1, HasGrade 1 e := consGrade gx8197 (consGrade gx8198 (consGrade gx8212 (consGrade gx8228 (consGrade gx8260 (consGrade gx8324 (Y2ok))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma px8196 : Imp [] 8196 11 := imp_okE (e := (8196,11)) (Q := pr X1 8196) (Or.inl rfl) (by decide +kernel) (fun e he => X1ok e (List.mem_of_mem_filter he))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma gx8196 : HasGrade 1 (8196,11) := checkedGrade (before := Y1) (e := (8196,11)) px8196 (fun e he => by simpa [gradedRow] using Y1ok e he) (by decide +kernel)
def X0 : List (ℕ × ℕ) := [(8196, 11)] ++ X1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma X0ok : ∀ e ∈ X0, Imp [] e.1 e.2 := consFloor px8196 (X1ok)
def Y0 : List (ℕ × ℕ) := [(8196, 11)] ++ Y1
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma Y0ok : ∀ e ∈ Y0, HasGrade 1 e := consGrade gx8196 (Y1ok)
def PP : List (ℕ × ℕ) := (8196,11) :: P2
lemma PPok : ∀ e ∈ PP, Imp [] e.1 e.2 := consFloor px8196 P2ok
def GG : List (ℕ × ℕ) := (8196,11) :: G2
lemma GGok : ∀ e ∈ GG, HasGrade 1 e := consGrade gx8196 G2ok
end PEqualNP.Outside.L_meta_33286.Grade
namespace PEqualNP.Outside.L_meta_33286.Grade.BinarySearch.Memo
abbrev Words := List (Nat × Nat × Nat × Nat × Nat)
abbrev Key := Nat × Nat × Nat × Nat × Nat × Words
def storeWord (w : W) : Nat × Nat × Nat × Nat × Nat := (w.s,w.a,w.b,w.c,w.r)
def loadWord (w : Nat × Nat × Nat × Nat × Nat) : W := ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2⟩
lemma roundWords (v : List W) : (v.map storeWord).map loadWord = v := by
  induction v with
  | nil => rfl
  | cons w v ih => cases w; simp only [List.map_cons,ih]; rfl
noncomputable def entry (l m g K : Nat) (e : Key) : Bool :=
  let (kind,fuel,k,t,z,ws) := e
  if kind == 0 then look l m g fuel k t z (ws.map loadWord)
  else look1 l m g K fuel k t z (ws.map loadWord)
abbrev Oracle := Nat → Nat → Nat → Nat → Key → Bool
def Good (h : Oracle) := ∀ l m g K key, h l m g K key = true → entry l m g K key = false
noncomputable def alt0 (h : Oracle) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun j ih k t z v => if k ≤ 11 then
      (if h l m g K (0,j+1,k,t,z,v.map storeWord) then false else look l m g (j+1) k t z v)
    else Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1)) fuel
lemma eq0 {h : Oracle} (ok : Good h) (l m g K fuel : Nat) :
    alt0 h l m g K fuel = look l m g fuel := by
  induction fuel with
  | zero => rfl
  | succ j ih =>
    funext k t z v
    simp only [alt0,Nat.rec_add_one]
    split
    · split
      next hh =>
        have he := ok l m g K (0,j+1,k,t,z,v.map storeWord) hh
        simpa only [entry, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,roundWords] using he.symm
      next => rfl
    · change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv (alt0 h l m g K j) l m g k t z v y)) true (Nat.ble v.length 1)) = _
      rw [ih]
      rfl
noncomputable def alt1 (h : Oracle) (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun j ih k t z v => if k ≤ 11 then
      (if h l m g K (1,j+1,k,t,z,v.map storeWord) then false else look1 l m g K (j+1) k t z v)
    else Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (alt0 h l m g K K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) fuel
lemma eq1 {h : Oracle} (ok : Good h) (l m g K fuel : Nat) :
    alt1 h l m g K fuel = look1 l m g K fuel := by
  induction fuel with
  | zero => rfl
  | succ j ih =>
    funext k t z v
    simp only [alt1,Nat.rec_add_one]
    split
    · split
      next hh =>
        have he := ok l m g K (1,j+1,k,t,z,v.map storeWord) hh
        simpa only [entry, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,roundWords] using he.symm
      next => rfl
    · change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (alt0 h l m g K K) l m g k t z v y) true
        (node ((alt1 h l m g K j) (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1)) = _
      rw [ih,eq0 ok]
      rfl
noncomputable def topM (h : Oracle) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (alt0 h l m g K K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (alt1 h l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def startM (h : Oracle) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topM h l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def checkM (h : Oracle) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startM h l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - t - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma topM_eq {h : Oracle} (ok : Good h) (l m g K H ph k t z v) :
    topM h l m g K H ph k t z v = topC l m g K H ph k t z v := by
  simp only [topM,topC,eq0 ok,eq1 ok]
lemma startM_eq {h : Oracle} (ok : Good h) (l m g B K t p H ph v) :
    startM h l m g B K t p H ph v = startv l m g B K t p H ph v := by
  simp only [startM,startv,topM_eq ok]
lemma checkM_eq {h : Oracle} (ok : Good h) (E Q Z K t H ph) :
    checkM h E Q Z K t H ph = chk E Q Z K t H ph := by
  simp only [checkM,chk,startM_eq ok]
end PEqualNP.Outside.L_meta_33286.Grade.BinarySearch.Memo
namespace PEqualNP.Outside.L_meta_33286.Grade.BinarySearch.Memo
def rl : Nat := 0xfffffff7ffffbffffffdffffffefffffff7fffefffffff7ffff7ffffffbffffbffffffdffff7ffffffbffff7ffffbffeddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf7bdffdffdf7ff0000000000000000000000000000000000000000000000000000000000000000
def rm0 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffdffffffeffffefffffff7ffff7ffffffbfffefffffff7fffefffff7ffdbb5eed7baf6f77ff7776faeeffeedf5ddffddf7bdffdffdeedf7b7ddf7bdbeefbddf77ff7dffddbebbbffbbef7bffbffbbef7bffbffbeffe0000000000000000000000000000000000000000000000000000000000000000fffffff7ffffbffffffdffffffefffffff7fffefffffff7ffff7ffffffbffffbffffffdffff7ffffffbffff7ffffbffeddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def rg : Nat := 0x1084210842108421084210842108421084210
def Items (a : List Key) : Prop := ∀ e ∈ a, entry rl rm0 rg 13 e = false
lemma itemCons {a b} (h : entry rl rm0 rg 13 a = false) (r : Items b) : Items (a :: b) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact r e he
def Pages (b : List (List Key)) : Prop := ∀ a ∈ b, Items a
lemma pageCons {a b} (h : Items a) (r : Pages b) : Pages (a :: b) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact r e he
lemma emptyItems : Items [] := by simp [Items]
lemma emptyPages : Pages [] := by simp [Pages]
lemma pickPage {b : List (List Key)} (h : Pages b) (i : Nat) : Items (b.getD i []) := by
  induction b generalizing i with
  | nil => exact emptyItems
  | cons a b ih =>
    cases i with
    | zero => exact h a (List.mem_cons_self ..)
    | succ i => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i
def memoIndex (k : Key) : Nat := ((k.2.2.2.2.2.foldl (fun acc w => acc + w.1 % 65521) 0) + k.2.2.2.2.1 % 65521) % 64
def pat0 : Nat := 0x1ffffffefffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000201080422c0846004444c088c0089811180118621801800000000000000000000000040001000000002000000020020000000200200008000000000000000000000000000000000000000000000000000000000000000000fffff007ffffbff00001ff80000ffc00007e000ffc00007e0007fe00003f0003ff00001f0007fe00003f0007e0003e00ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffe000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000
def pat1 : Nat := 0xfffffff00000fffff0000000000000020100200000202004000404008400940100180000000040080002004401002140180008080108012802003080128020030a00c0000000000000000000000000000000000000000000000000000000000000000108954b042268412552c2092a9610494cb0425608494ab0424d0224a35821268092499c111755bddbb821257ffff829600200080103038000003010700006020e000e03de000ffe00600180e03c0c0701ee038003effe0c041c001c07bc001ffdc07bc001ffdf7ff0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def pat2 : Nat := 0x1ffffffefffff000000000000000000000000000000000000000000000000000000000000000fffffff00000fffff0000201080422c2856024444c28ac04898515809586b581181800000000400800020044014021501800080a0108012a0220308012a022030a80c0000000000000000000000000000000000000000000000000000000000000000fffff4b7ffffbff2552dff92a96ffc94cb7e256ffc94ab7e24d7fe4a35bf126bff2499df1177ffddbbbf1257ffffbe96ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffe00600180e03c0c0701ee038003effe0c041c001c07bc001ffdc07bc001ffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w0 : Nat × Nat × Nat × Nat × Nat := (pat2,0x80000000000000000000000000000,0x0,0x80000000000000000000000000000,0)
def w1 : Nat × Nat × Nat × Nat × Nat := (pat0,0x108421080000000000000000000800000000,0x0,0x108421080000000000000000000800000000,3)
def pat3 : Nat := 0x1ffffffe00000000000000000000000000000001ffffffe00000fffffff000007ffffffbfffe0000000000000000000002800a002a900041c7076a800858ed50010d1965010e10e0600019140000c8a000086243c010e1daa0022a32ca022c22c32ca0234234308f00000000000000000000000000000000000000000000000000000000000000000fbddc811088c1008e2048047102201270110938bc3eee110918571f71c8848c2acfaccdffff0106111842490844981021c007001d7800000383b7c0000076f800000efbc0000000f0003dbe0001edf0000efbbff80000edf000001df780000001df780000001f7ff0f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00
def w2 : Nat × Nat × Nat × Nat × Nat := (pat3,0x20000010000100020004200000008000,0x0,0x20000010000100020004200000008000,3)
def pat4 : Nat := 0x7ffffffbffffffdffffffeffffc000000000000000000000000000000000000000000000000000000001934c4d31024621e000000000380000000700000007007018edc62619c63130ce311843c060f00000001c0000001c01c0000001c01c0007000000000000000000000000000000000000000000000000000000000000000000fc000c07e0003f0fff01f87ff80fc3ffc07fffec03f00041e00601f80020f00300fc0010f80601f80020f0041f002180ddaf76bdd7b7bbff8000000000000000000000000000000f76fbdbeefbdedf77deefbbffbeffe000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000
def w3 : Nat × Nat × Nat × Nat × Nat := (pat4,0x100000004210840000000000000040000000,0x0,0x100000004210840000000000000040000000,3)
def pat5 : Nat := 0x7ffffff80000000000000000001ffffffeffffe0000000000000000000000000000000000000000000011a4a000000000110222230442600000004800000048048148925359125000000000002200088113022130230c41301300000012012000480000000000000000000000000000000000000000000000000000000000000000083e003841f003e8ffce10478070823c03841e00be3cff87ffff18107e0108f00c083f00887018107e0108f0210f01070ddaf0000000000003bbb7d777ff00000000000000000000f76fbdbeefbc000000000000000000edf5ddffddf7bdffdffc0000000000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000
def w4 : Nat × Nat × Nat × Nat × Nat := (pat5,0x8000004000002108400000000002000000,0x0,0x8000004000002108400000000002000000,3)
def pat6 : Nat := 0x3ffffffc000000000000000000000000fffffff7ffff00000000000000000000000000000000080006928000000881100000011044608826000000240240a449000000029ac89280001100044088c1108c00000088088230c4098098002400000000000000000000000000000000000000000000000000000000000000000421e026210f0204f0099f27fe4c4123826211c02120f06211e0579e79f3ffff830430f0444c060861e0848e1088e084cc00076bc000000003b80000000076faeeffe00000000000f76f80000001edf77de00000000000edf5ddffc00000000001df7bdffdffc00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000
def w5 : Nat × Nat × Nat × Nat × Nat := (pat6,0x400000200002000021080000000100000,0x0,0x400000200002000021080000000100000,3)
def pat7 : Nat := 0x1ffffffe000000000000000000000000000007ffffff80000fffffff7fffe00000000001000401806500460010022008c200440118c501813813002002800c9014006481d5008a582304008804318a0304704618a030470462c12800000000000000000000000000000000000000000000000000000000000000002111a140844b082498504124c28f8bfe94084a410908d408496044845a0424b2aef2ee8222a55dd5dd3ffff04225042801800601c0378000003801700007002e0000ef81effe00007003c00ef81e0077c0ef80003e000e005c0001df03dffc001df03dffc001f0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def pat8 : Nat := 0x1ffffffe000000000000000000000000000007ffffff80000fffffff7fffefffff000001000401806510460010022208c200444118c509c13813802002800c9094006485d5108a5c2384008884318a1384704718a138470472e12c00000000000000000000000000000000000000000000000000000000000000003199f5f0c66f8c36dd7c61b6ebef8ffedf0c6f618d9cff0c6df066ce7f8636faaff6ffc333f55fddffbffff7ffff86be01a00681d037b800003b01770007602ee000efbdeffeffe07603d80efbdec077deefb8003effeec05dc001df7bdffdffddf7bdffdffdf7ff0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w6 : Nat × Nat × Nat × Nat × Nat := (pat8,0x10000000000,0x0,0x10000000000,0)
def pat9 : Nat := 0x1ffffffefffff000000000000000000000000001ffffffe00000fffffff000007ffffffbfffe0000000000000000000002810a042ad08461c7476e888c58edd1118d19e7218e18e0600019140000c8a000086243c010e1daa0022a32ca022c22c32ca0234234308f00000000000000000000000000000000000000000000000000000000000000000fffff817ffffbff8e205ffc7102ffd27017e938fffeee17e9187fff71cbf48c3fffaccdffff7fe6111bf2497e449bf02ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef0003dbe0001edf0000efbbff80000edf000001df780000001df780000001f7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f000f000f000f000f00
def w7 : Nat × Nat × Nat × Nat × Nat := (pat9,0x20000000000000000000000000000000,0x0,0x20000000000000000000000000000000,0)
def w8 : Nat × Nat × Nat × Nat × Nat := (pat7,0x1000000800008001004010000000400,0x0,0x1000000800008001004010000000400,3)
def w9 : Nat × Nat × Nat × Nat × Nat := (pat1,0x80000040000400080210000000020,0x0,0x80000040000400080210000000020,3)
def pat10 : Nat := 0x3ffffffc000000000000000000000000fffffff7ffff000000000000fffffff00000fffff0000800069280020108a1100020211444648c26840094250258a4490000400a9aca92c4011121445888c9188d0801288a08b2b0d689a09b0a24c0000000000000000000000000000000000000000000000000000000000000000529f56f252f6a45f55bdf2ffede516bcef253d62969faf253ed57befbfbffff839679fc555f57bdfbf8a5af7ffff8adec02076bc103038003b83010700076faeeffee03de000ffef76f8180e03dedf77dee038003effeedf5ddffdc07bc001ffddf7bdffdffdf7ff0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w10 : Nat × Nat × Nat × Nat × Nat := (pat10,0x80000000000000,0x0,0x80000000000000,0)
def pat11 : Nat := 0x7ffffffbffffffdffffffeffffc000000000000000000000000000000000000fffffff00000fffff0001934c4d31026631e200000202384000404708400947107198edc6261dc6b130ee355853c274f18000809c1080129c21c3080129c21c30a70c0000000000000000000000000000000000000000000000000000000000000000fc895cb7e226bf1fff2df8fff96fc7ffcb7fffec87f4ab45e4d623fa35a2f26b09fc99d1f9775bfdbba2f257ffffa396ddaf76bdd7b7bbff8003010700006020e000e03de000ffef76fbdbeefbdedf77deefbbffbeffe0c041c001c07bc001ffdc07bc001ffdf7ff0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
def w11 : Nat × Nat × Nat × Nat × Nat := (pat11,0x40000000000000000000000,0x0,0x40000000000000000000000,0)
def pat12 : Nat := 0x7ffffff80000000000000000001ffffffeffffe000000000000000000000000fffffff00000fffff00011a4a0000002011122222324626400040448840094490499489253595258000200440122214899130a29312b0d6932133080129221230a48c000000000000000000000000000000000000000000000000000000000000000093e957b45f26be9ffded24faaf6927d4fb45e56be7dffb7ffff1a34ff5929f68c9a7f9c99775dbdffb929f57ffff92f6ddaf0080103038003bbb7d777ff06020e000e03de000ffef76fbdbeefbc0c0701ee038003effeedf5ddffddf7bdffdffdc07bc001ffdf7ff0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w12 : Nat × Nat × Nat × Nat × Nat := (pat12,0x400000000000000000,0x0,0x400000000000000000,0)
def pat13 : Nat := 0x1ffffffefffff7ffffff80000000000000000001ffffffeffffe0000000000000000000000000000000000000000000013a5a80422c0847106666f0cce60898111c8118621c81c8148925359125000000000006200188113022330230c43303300000032032000c800000000000000000000000000000000000000000000000000000000000000000fffff387ffffbffffce1fff8070fffc0387fe00fffcff87ffff7ff07e03f8f03ff83f01f8707ff07e03f8f07f0f03e70ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbc000000000000000000edf5ddffddf7bdffdffc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
def w13 : Nat × Nat × Nat × Nat × Nat := (pat13,0x8000000000000000000000000000000000,0x0,0x8000000000000000000000000000000000,0)
def pat14 : Nat := 0x7ffffffbffffffc000000000001ffffffeffffefffffff7ffff0000000000000000000000000000000019a4a692800000198332230443704460886e0000006c06c1ecdb535912529ac892800033000cc19bc331bc230c41b81b8230c41b81b8006c00000000000000000000000000000000000000000000000000000000000000000c3fe03e61ff03ecffcf9f67fe7cc33f83e61fc0bf3cffe7ffff5f9e7ff3ffff8f0c3ff0cc7c1e187fe18cfe318fe187cddaf76bc000000003bbb7d777ff76faeeffe00000000000f76fbdbeefbdedf77de00000000000edf5ddffddf7bdffdffddf7bdffdffc00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0000
def w14 : Nat × Nat × Nat × Nat × Nat := (pat14,0x2000000000000000000000,0x0,0x2000000000000000000000,0)
def pat15 : Nat := 0x1ffffffefffff00000003ffffffc000000000000000000000000fffffff7ffff000000000000000000000000000000000a010e96a2c0846885544c088d10cde199a6118621a41a40a449000000029ac89280005100144088c1128c00000288288230c429829800a400000000000000000000000000000000000000000000000000000000000000000fffff267ffffbfff0099ffffe4cffe38267f1c0ffe0f067f1e07ffe79f3ffffbff430f1f44c7fe861e3f48e7e88e3e4cddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76f80000001edf77de00000000000edf5ddffc00000000001df7bdffdffc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f0000
def w15 : Nat × Nat × Nat × Nat × Nat := (pat15,0x400000000000000000000000000000000,0x0,0x400000000000000000000000000000000,0)
def pat16 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffc000000000000000000000000000000000000000000000000000000001b35ccd732e4e67e04444c088f80898111f0118621f01f018edc62619c63130ce311847c061f00000003c0000003c03c0000003c03c000f000000000000000000000000000000000000000000000000000000000000000000fffffc07ffffbfffff01fffff80fffffc07fffeffff0007fe007fff8003ff003fffc001ff807fff8003ff007ff003f80ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffe000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000
def w16 : Nat × Nat × Nat × Nat × Nat := (pat16,0x100000000000000000000000000000000000,0x0,0x100000000000000000000000000000000000,0)
def pat17 : Nat := 0x7ffffff80000001ffffffe00001ffffffeffffe0000000000007ffffff80000fffffff7fffe0000000011b4a040180650156223232642ec200440598c50185b85b14a927b59db514006481d502aa58ab1530aa1733bac717717618a031671662c5a80000000000000000000000000000000000000000000000000000000000000000a3f1a3c49f4b3eaffcf1457cc78fabfebc49ea4bebcffc7ffff1c587fa14afb2eef3fe8aa7a5ddd7fd3ffff252f51478ddaf0601c03780003bbb7d777ff7002e0000ef81effe000f76fbdbeefbde0077c0ef80003e000edf5ddffddf7bdffdffddf03dffc001f0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w17 : Nat × Nat × Nat × Nat × Nat := (pat17,0x8000000000000000000,0x0,0x8000000000000000000,0)
def pat18 : Nat := 0x3ffffffdffffffe00000000000000000fffffff7ffff7ffffff80000fffffff7fffe00000000081006d29806500ce1110022019c6464c8378c5018378370a6492800c903daceda9d5019a58670c8c990cf18a030cf0ce3bac70df0de2c3680000000000000000000000000000000000000000000000000000000000000000631fa36294fb286f98d9f37fe6cf9bfeb6295e431b0fd6295f657de7df3ffffabef3ef8666e57dd7df3ffff14aaf0c6cc18076bdc03780003bb8017000076faeeffeef81effe000f76fbc00ef81edf77deef80003e000edf5ddffddf03dffc001df7bdffdffdf0000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w18 : Nat × Nat × Nat × Nat × Nat := (pat18,0x1000000000000000,0x0,0x1000000000000000,0)
def pat19 : Nat := 0x7ffffffbffffffdffffffeffffdffffffeffffe0000000000000000000000000000000000000000000019b4e4d31024621f0222230443e000000078000000780781cede73799e73130ce311843e060f81130221f0230c41f01f0000001e01e0007800000000000000000000000000000000000000000000000000000000000000000ffe00f87ff003f8fffe1fc7fff0fe3fff87fffefe3fff87ffff781ffe030ff03c0fff018ff0781ffe030ff061ff031f0ddaf76bdd7b7bbffbbbb7d777ff00000000000000000000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f00000000
def w19 : Nat × Nat × Nat × Nat × Nat := (pat19,0x4000000000000000000000000000,0x0,0x4000000000000000000000000000,0)
def pat20 : Nat := 0x7ffffffbffffffdffffffeffffc000000000000fffffff7ffff000000000000000000000000000000001934c6d39024621e81100000039044608876000000740741aedd62619c639bccf391843d060f4088c111cc000001c81c8230c41d81d8007400000000000000000000000000000000000000000000000000000000000000000fe1e0e67f0f03f4fff99fa7ffccfd3ffe67fffee13ff0661fe0779ff9f3ffffb30ff0f14fcc661fe1e28f8e51f8e29ccddaf76bdd7b7bbffbb80000000076faeeffe00000000000f76fbdbeefbdedf77deefbbffbeffeedf5ddffc00000000001df7bdffdffc00000f0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0f0f0f0f0f0f00000f0f0000
def w20 : Nat × Nat × Nat × Nat × Nat := (pat20,0x200000000000000000000000000,0x0,0x200000000000000000000000000,0)
def pat21 : Nat := 0x1ffffffefffff000000000000001ffffffe000000000000000000000000000007ffffff80000fffffff7fffe00000000021108443ac6d46464454c2a8c8ca98551919dd63993993002002800c9014006481d5048a592304008824318a0324724618a032472462c9280000000000000000000000000000000000000000000000000000000000000000fffff147ffffbff49851ffa4c28ffffe947e4a4ffd08d47e4967fe845a3f24b3fff2ee9f22a7ffd5dd3ffff7e2253e28ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffe07003c00ef81e0077c0ef80003e000e005c0001df03dffc001df03dffc001f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w21 : Nat × Nat × Nat × Nat × Nat := (pat21,0x1000000000000000000000000000000,0x0,0x1000000000000000000000000000000,0)
def pat22 : Nat := 0x1ffffffe0000000000003ffffffc000000000001ffffffe00000fffffff7ffff7ffffffbfffe000000000000000000000a800e92aa900049c7176a800958ed70892f1965012e12e0e44919140002dae892886253c014e1dae112ae32ca02ac2ac33ce42bc2bc30af00000000000000000000000000000000000000000000000000000000000000000fbdfca7318fc304fe29df27ff4e6133f27319f8bd3efe7319f8579f79fbffffabcfbcfdffff070e71f8c6cf18ccf894edc0076bdd78000003bbb7c0000076faeeffeefbc0000000f76fbdbe0001edf77deefbbff80000edf5ddffddf780000001df7bdffdffdf7ff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f00
def w22 : Nat × Nat × Nat × Nat × Nat := (pat22,0x20000000000000000,0x0,0x20000000000000000,0)
def pat23 : Nat := 0x1ffffffe00000000000000000000000000000001ffffffe00000fffffff000007ffffffbfffefffffff00000fffff00002800a002a920141e7076aa0285ced54050d9d65950f10f8600019144008c8a2004c6343e150f9daa80a2b3acb2a2e22f3acb2a362373a8fc0000000000000000000000000000000000000000000000000000000000000000fbdddcb14aae941af72ca0d7b96305b7cb14b7ebc7feeb14b5d573ff3d8a5aeaadfedddffff55bfdbb8636d7ffff83961c207081d7b03800383b7d0700076fa0e000efbde000ffef0603dbee03dedf701eefbbffbeffeedf41c001df7bc001ffddf7bc001ffdf7ff0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w23 : Nat × Nat × Nat × Nat × Nat := (pat23,0x200000000000,0x0,0x200000000000,0)
def pat24 : Nat := 0x1ffffffe000007ffffff80000000000000000001ffffffeffffefffffff000007ffffffbfffe0000000000000000000013a4aa002a900051c7276b844a78ed50014d1965014e14e168925b5d1250c8a000086263c018e1dba2233a33ce433c33c32ca033433430cf00000000000000000000000000000000000000000000000000000000000000000fbfdcb951f8c3e8ffee5847f172a23e73951f38be3eff97ffff5f1f7fc98cfc2ecfbfcdffff19167f194af9294f99172ddaf7001d78000003bbb7d777ff76f800000efbc0000000f76fbdbeefbdedf0000efbbff80000edf5ddffddf7bdffdffddf780000001f7ff0f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f000f00
def w24 : Nat × Nat × Nat × Nat × Nat := (pat24,0x100000000000000000000,0x0,0x100000000000000000000,0)
def pat25 : Nat := 0x1ffffffe000007ffffffbffffffdffffffeffffdffffffe00000fffffff000007ffffffbfffe000000000000000000001bb4ced33ab4625fc7076a800bd8ed50017d1965017e17e1eedc7b759c63dbace319e67fc61fe1daa003ea32ca03ec3ec32ca03f43f430ff00000000000000000000000000000000000000000000000000000000000000000ffddcc17e88c3f0fff05f87ff82fc3ffc17fffefc3fee151f18771ff1ca8f8c3acfeccdffff611f911a4f4949f49a182ddaf76bdd7b7bbffb83b7c0000076f800000efbc0000000f76fbdbeefbdedf77deefbbffbeffeedf000001df780000001df780000001f7ff0f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f000f000f000f00
def w25 : Nat × Nat × Nat × Nat × Nat := (pat25,0x10000000000000000000000000,0x0,0x10000000000000000000000000,0)
def pat26 : Nat := 0x7ffffffbffffffdffffffeffffdffffffeffffe000000000000000000000000fffffff00000fffff00019b4e4d31026631f2222232463e400040478840094790799cede7379de7b130ee355853e274f99130a29f12b0d69f21f3080129e21e30a78c0000000000000000000000000000000000000000000000000000000000000000ffe95fb7ff26bf9fffedfcffff6fe7fffb7fffefe7fffb7ffff7a3fff5b2ff6bc9fff9d9ff77dbfffbb2ff57ffffb3f6ddaf76bdd7b7bbffbbbb7d777ff06020e000e03de000ffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffdc07bc001ffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a
def w26 : Nat × Nat × Nat × Nat × Nat := (pat26,0x0,0x0,0x0,0)
def pat27 : Nat := 0x7ffffffbffffffdffffffeffffc0000000000000000000000007ffffff80000fffffff7fffe000000001934c4d31826721e60010022038c200440718c50187387318edc6a61dd63530eeb1dd43ca78f30400881c318a031c71c618a031c71c62c7280000000000000000000000000000000000000000000000000000000000000000fd11ad47e44b3f2fff51f97ffa8fcbffd47fffed0bf8d449e96645fc5a24f4b3aefeee92faa75dfddd3ffff45f2525a8ddaf76bdd7b7bbff803801700007002e0000ef81effe000f76fbdbeefbdedf77deefbbffbeffee005c0001df03dffc001df03dffc001f0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
def w27 : Nat × Nat × Nat × Nat × Nat := (pat27,0x800000000000000000000000,0x0,0x800000000000000000000000,0)
def pat28 : Nat := 0x1ffffffefffff000000000000000000000000001ffffffe00000fffffff000007ffffffbfffefffffff00000fffff00002810a042ad28561e7476ea8ac5cedd5158d9de7b58f18f8600019144008c8a2004c6343e150f9daa80a2b3acb2a2e22f3acb2a362373a8fc0000000000000000000000000000000000000000000000000000000000000000fffffcb7ffffbffaf72dffd7b96ffdb7cb7eb7effffeeb7eb5d7ffff3dbf5aebfffedddffff7fffdbbbf36d7ffffbf96ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef0603dbee03dedf701eefbbffbeffeedf41c001df7bc001ffddf7bc001ffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a
def w28 : Nat × Nat × Nat × Nat × Nat := (pat28,0x0,0x0,0x0,0)
def pat29 : Nat := 0x7ffffffbffffffdffffffeffffdffffffeffffe0000000000007ffffff80000fffffff7fffe0000000019b4e4d31826721f6223232643ec200440798c50187b87b1cede7b79df73530eeb1dd43ea78fb1530aa1f33bac71f71f618a031e71e62c7a80000000000000000000000000000000000000000000000000000000000000000fff1afc7ff4b3faffff1fd7fff8febfffc7fffefebfffc7ffff7c5fffa34ffb3eefffe9affa7ddfffd3ffff65ff535f8ddaf76bdd7b7bbffbbbb7d777ff7002e0000ef81effe000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf03dffc001f0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c
def w29 : Nat × Nat × Nat × Nat × Nat := (pat29,0x0,0x0,0x0,0)
def pat30 : Nat := 0x1ffffffe00000000000000000001ffffffe00001ffffffe00000fffffff000007ffffffbfffefffffff7fffe0000000002900a403a965045e7076aa208dced54411d9d75191f91f062003914c901c8a6481d724be592f1daa8826b3aea326f26e3aea32772763c9f80000000000000000000000000000000000000000000000000000000000000000fbdde9518ccf182cfa54c167d2af8bff9518dbcbcbeef518d9e575f75e8c6cf2aefaeedffff55df5ddbffff0c66d852a1d807601d7b78000383b7d7000076fae0000efbdeffe000f7003dbeef81edf77c0efbbffbe000edf5c0001df7bdffc001df7bdffc001f7ff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w30 : Nat × Nat × Nat × Nat × Nat := (pat30,0x4000000000000,0x0,0x4000000000000,0)
def pat31 : Nat := 0x3ffffffdffffffe00000000000000000fffffff7ffff7ffffff80000fffffff7fffefffff000081006d29806510ce1110022219c6464cc378c509c378378a6492800c90bdacedadd5119a5c678c8c998cf18a138cf0cf3bad78df0df2e36c0000000000000000000000000000000000000000000000000000000000000000739ff7f2d6ffac7fddfdf3ffefef9ffeff2d7f639f9fff2d7ff57fefffbffffabff7ffc777f57fdfffbffff7ffff8efec1a076bdd037b8003bbb017700076faeeffeefbdeffeffef76fbd80efbdedf77deefb8003effeedf5ddffddf7bdffdffddf7bdffdffdf7ff0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e
def w31 : Nat × Nat × Nat × Nat × Nat := (pat31,0x0,0x0,0x0,0)
def pat32 : Nat := 0x1ffffffefffff7ffffffbffffffc000000000001ffffffeffffefffffff7ffff000000000000000000000000000000001ba5ae96a2c0847987766f0ccf70cde199ee118621ec1ec1ecdb535912529ac892800073001cc19bc333bc230c43b83b8230c43b83b800ec00000000000000000000000000000000000000000000000000000000000000000fffff3e7ffffbffffcf9ffffe7cffff83e7ffc0fffcffe7ffff7ffe7ff3ffffbffc3ff1fc7c7ff87fe3fcfe7f8fe3e7cddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77de00000000000edf5ddffddf7bdffdffddf7bdffdffc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0000
def w32 : Nat × Nat × Nat × Nat × Nat := (pat32,0x0,0x0,0x0,0)
def pat33 : Nat := 0x7ffffffbffffffdffffffeffffc000000000000fffffff7ffff7ffffff80000fffffff7fffe000000001934c6d39826721ee1110022039c6464c8778c5018778771aedd6a61dd63dbcefb9dd43da78f70c8c991cf18a031cf1ce3bac71df1de2c7680000000000000000000000000000000000000000000000000000000000000000ff1faf67f4fb3f6fffd9fb7ffecfdbfff67fffef1bffd669ff677dffdf3ffffbbeffef96fee77dffdf3ffff55faf2decddaf76bdd7b7bbffbbb8017000076faeeffeef81effe000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf03dffc001df7bdffdffdf0000f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c
def w33 : Nat × Nat × Nat × Nat × Nat := (pat33,0x0,0x0,0x0,0)
def pat34 : Nat := 0x7ffffffbffffffdffffffeffffc000000000000fffffff7ffff000000000000fffffff00000fffff0001934c6d39026631ea1100020239444648c76840094750759aedd6261dc6b9bcef3d5853d274f5888c919cd080129ca1cb2b0d69da1db0a74c0000000000000000000000000000000000000000000000000000000000000000fe9f5ef7f2f6bf5fffbdfafffdefd7ffef7fffee97ffaf65fed77bffbfbffffb39ff9fd5fdf77bffbfaafaf7ffffabdeddaf76bdd7b7bbffbb83010700076faeeffee03de000ffef76fbdbeefbdedf77deefbbffbeffeedf5ddffdc07bc001ffddf7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a
def w34 : Nat × Nat × Nat × Nat × Nat := (pat34,0x0,0x0,0x0,0)
def pat35 : Nat := 0x1ffffffefffff000000000000001ffffffe000000000000000000000000000007ffffff80000fffffff7fffefffff000021108443ac6d56464454c2aac8ca98555919dd6bd93993802002800c9094006485d5148a5d23840088a4318a13a4724718a13a472472e92c0000000000000000000000000000000000000000000000000000000000000000fffff5f7ffffbff6dd7dffb6ebeffffedf7e6f6ffd9cff7e6df7fece7fbf36fbfff6ffdf33f7ffddffbffff7ffffbebeddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffe07603d80efbdec077deefb8003effeec05dc001df7bdffdffddf7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e
def w35 : Nat × Nat × Nat × Nat × Nat := (pat35,0x0,0x0,0x0,0)
def pat36 : Nat := 0x1ffffffe00000000000000000001ffffffe00001ffffffe00000fffffff000007ffffffbfffefffffff7fffefffff00002900a403a965145e7076aa228dced54451d9d759d1f91f862003914c909c8a6485d734be5d2f9daa88a6b3aeb3a6f26f3aeb3a772773e9fc0000000000000000000000000000000000000000000000000000000000000000fbddfdf1ceef9c3eff7ce1f7fbef8fffdf1cffebcffeff1cfdf577ff7f8e7efaaffeffdffff55ffdffbffff7ffff87be1da07681d7b7b800383b7d7700076faee000efbdeffeffef7603dbeefbdedf77deefbbffbeffeedf5dc001df7bdffdffddf7bdffdffdf7ff0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e
def w36 : Nat × Nat × Nat × Nat × Nat := (pat36,0x0,0x0,0x0,0)
def pat37 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffdffffffeffffe000000000000000000000000000000000000000000001bb5ecd732e4e67f06666f0ccfe0898111f8118621f81f81cede73799e73130ce311847e061f81130223f0230c43f03f0000003e03e000f800000000000000000000000000000000000000000000000000000000000000000ffffff87ffffbfffffe1ffffff0ffffff87fffeffffff87ffff7ffffe03fff03fffff01fff07ffffe03fff07fff03ff0ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000
def w37 : Nat × Nat × Nat × Nat × Nat := (pat37,0x0,0x0,0x0,0)
def pat38 : Nat := 0x1ffffffefffff00000003ffffffc000000000000000000000000fffffff7ffff000000000000fffffff00000fffff0000a010e96a2c28568a5544c28ad14cde59da69586b5a51a58a4490000400a9aca92c4015121545888c91a8d08012a8a28b2b0d6a9a29b0aa4c0000000000000000000000000000000000000000000000000000000000000000fffff6f7ffffbfff55bdffffedeffebcef7f3d6ffe9faf7f3ed7ffefbfbffffbff679fdf55f7ffdfbfbf5af7ffffbededdaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76f8180e03dedf77dee038003effeedf5ddffdc07bc001ffddf7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w38 : Nat × Nat × Nat × Nat × Nat := (pat38,0x0,0x0,0x0,0)
def pat39 : Nat := 0x7ffffffbffffffdffffffeffffc0000000000000000000000007ffffff80000fffffff7fffefffff0001934c4d31826731e60010022238c200444718c509c7387398edc6a61dd6b530eeb5dd53ca7cf38400889c318a139c71c718a139c71c72e72c0000000000000000000000000000000000000000000000000000000000000000fd99fdf7e66fbf3fff7df9fffbefcfffdf7fffed8ffcff4dedf667fe7fa6f6fbaffeffd3fbf75ffdffbffff7ffffa7beddaf76bdd7b7bbff803b01770007602ee000efbdeffeffef76fbdbeefbdedf77deefbbffbeffeec05dc001df7bdffdffddf7bdffdffdf7ff0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e
def w39 : Nat × Nat × Nat × Nat × Nat := (pat39,0x0,0x0,0x0,0)
def pat40 : Nat := 0x1ffffffefffff00000003ffffffdffffffe00000000000000000fffffff7ffff7ffffff80000fffffff7fffe000000000a110ed6bac6d46ce5554c2a8d9cede5d9b79dd639b79b70a6492800c903daceda9d5059a59670c8c992cf18a032cf2ce3bac72df2de2cb680000000000000000000000000000000000000000000000000000000000000000fffff367ffffbfff98d9ffffe6cffffeb67f5e4fff0fd67f5f67ffe7df3ffffbfff3ef9f66e7ffd7df3ffff7eaaf3e6cddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbc00ef81edf77deef80003e000edf5ddffddf03dffc001df7bdffdffdf0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c
def w40 : Nat × Nat × Nat × Nat × Nat := (pat40,0x0,0x0,0x0,0)
def pat41 : Nat := 0x1ffffffefffff00000003ffffffc000000000001ffffffe00000fffffff7ffff7ffffffbfffe000000000000000000000a810e96aad08469c7576e888d58edf199af19e721ae1ae0e44919140002dae892886253c014e1dae112ae32ca02ac2ac33ce42bc2bc30af00000000000000000000000000000000000000000000000000000000000000000fffffa77ffffbfffe29dfffff4efff3f277f9f8fffefe77f9f87fff79fbffffbfffbcfdffff7fee71fbf6cf7eccfbf4eddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbe0001edf77deefbbff80000edf5ddffddf780000001df7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f000f0f0f00
def w41 : Nat × Nat × Nat × Nat × Nat := (pat41,0x0,0x0,0x0,0)
def pat42 : Nat := 0x1ffffffe000007ffffffbffffffc000000000001ffffffeffffefffffff7ffff7ffffffbfffe000000000000000000001ba4ae92aa900059c7376b844b78ed70896f1965016e16e1ecdb5b5d1252dae892886273c01ce1dbe333be33ce43bc3bc33ce43bc3bc30ef00000000000000000000000000000000000000000000000000000000000000000fbffcbf71ffc3ecffefdf67ff7ee33ff3f71ff8bf3efff7ffff5f9f7ffbffffafcfbffdffff1f1e7ff9ceff39cff997eddaf76bdd78000003bbb7d777ff76faeeffeefbc0000000f76fbdbeefbdedf77deefbbff80000edf5ddffddf7bdffdffddf7bdffdffdf7ff0f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0f000f0f0f0f0f0f0f00
def w42 : Nat × Nat × Nat × Nat × Nat := (pat42,0x0,0x0,0x0,0)
def pat43 : Nat := 0x1ffffffe000007ffffff80000001ffffffe00001ffffffeffffefffffff000007ffffffbfffefffffff7fffe0000000013b4aa403a965055e7276ba64afced54415d9d75195f95f16a927b5ddb51c8a6481d726be59af1dbaaa37b3bee737f37e3aea33773763cdf80000000000000000000000000000000000000000000000000000000000000000fbfdebd59fcf3eaffef5c57fd7afabffbd59fbcbebeffd7ffff5f5f7fe9ceff2eefbfedffff5ddf7fdbffff2d6fd957addaf7601d7b780003bbb7d777ff76fae0000efbdeffe000f76fbdbeefbdedf77c0efbbffbe000edf5ddffddf7bdffdffddf7bdffc001f7ff0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c
def w43 : Nat × Nat × Nat × Nat × Nat := (pat43,0x0,0x0,0x0,0)
def pat44 : Nat := 0x7ffffff80000001ffffffe00001ffffffeffffe0000000000007ffffff80000fffffff7fffefffff00011b4a040180651156223232662ec200444598c509c5b85b94a927b59db594006485d512aa5cab9530aa9733bad797717718a139671672e5ac0000000000000000000000000000000000000000000000000000000000000000b3f9f7f4df6fbebffdfd65feefefaffeff4def6befdfff7ffff1e7cfff96bffaeff7ffcbb7f5dfdfffbffff7ffff96feddaf0681d037b8003bbb7d777ff7602ee000efbdeffeffef76fbdbeefbdec077deefb8003effeedf5ddffddf7bdffdffddf7bdffdffdf7ff0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e
def w44 : Nat × Nat × Nat × Nat × Nat := (pat44,0x0,0x0,0x0,0)
def pat45 : Nat := 0x1ffffffe000007ffffffbffffffdffffffeffffdffffffeffffefffffff000007ffffffbfffe000000000000000000001bb4eed33ab4625fc7276b844bf8ed50017d1965017e17e1eede7b7d9e73dbace319e67fc61fe1dba223fa33ce43fc3fc32ca03f43f430ff00000000000000000000000000000000000000000000000000000000000000000fffdcf97ff8c3f8fffe5fc7fff2fe3fff97fffefe3fff97ffff7f1fffcb8ffc3ecfffcdffff791fff1b4ff969ff9b1f2ddaf76bdd7b7bbffbbbb7d777ff76f800000efbc0000000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf780000001f7ff0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f0f000f00
def w45 : Nat × Nat × Nat × Nat × Nat := (pat45,0x0,0x0,0x0,0)
def pat46 : Nat := 0x1ffffffe000007ffffffbffffffdffffffeffffdffffffe00000fffffff000007ffffffbfffefffffff7fffe000000001bb4ced33ab6725fe7076aa20bdced54417d9d75197f97f1eedc7b75dd63dbaeeb1df67fe79ff1daa883eb3aea33ef3ee3aea33f73f63cff80000000000000000000000000000000000000000000000000000000000000000ffdded57eccf3f2fff55f97ffaafcbffd57fffefcbfef559f9e775ff5eacfcf3aefeeedffff75dfdddbffff4df6da5aaddaf76bdd7b7bbffb83b7d7000076fae0000efbdeffe000f76fbdbeefbdedf77deefbbffbeffeedf5c0001df7bdffc001df7bdffc001f7ff0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c
def w46 : Nat × Nat × Nat × Nat × Nat := (pat46,0x0,0x0,0x0,0)
def pat47 : Nat := 0x1ffffffefffff7ffffff80000000000000000001ffffffeffffefffffff000007ffffffbfffe0000000000000000000013a5aa042ad08471c7676f8cce78edd111cd19e721ce1ce168925b5d1250c8a000086263c018e1dba2233a33ce433c33c32ca033433430cf00000000000000000000000000000000000000000000000000000000000000000fffffb97ffffbffffee5ffff172fffe7397ff38fffeff97ffff7fff7fcbfcfc3fffbfcdffff7ff67f1bfaf97f4f9bf72ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf0000efbbff80000edf5ddffddf7bdffdffddf780000001f7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f0f0f0f0f000f00
def w47 : Nat × Nat × Nat × Nat × Nat := (pat47,0x0,0x0,0x0,0)
def pat48 : Nat := 0x1ffffffe0000000000003ffffffc000000000001ffffffe00000fffffff7ffff7ffffffbfffefffffff00000fffff0000a800e92aa920149e7176aa0295ced748d2f9d65952f12f8e4491914400adaea92cc6353e154f9dae91aaf3acb2aae2af3bcf6abe2bf3aafc0000000000000000000000000000000000000000000000000000000000000000fbdfdef35afeb45ff7bdf2fffde717bfef35bfebd7ffef35bfd57bffbfbffffabdffdfdffff57bffbf8e7ef7ffff8bdedc2076bdd7b038003bbb7d0700076faeeffeefbde000ffef76fbdbee03dedf77deefbbffbeffeedf5ddffddf7bc001ffddf7bdffdffdf7ff0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a
def w48 : Nat × Nat × Nat × Nat × Nat := (pat48,0x0,0x0,0x0,0)
def pat49 : Nat := 0x1ffffffefffff000000000000001ffffffe00001ffffffe00000fffffff000007ffffffbfffefffffff7fffe0000000002910a443ad6d465e7476eaa8cdcedd5519d9df7399f99f062003914c901c8a6481d724be592f1daa8826b3aea326f26e3aea32772763c9f80000000000000000000000000000000000000000000000000000000000000000fffff957ffffbffcfa55ffe7d2afffff957edbcfffeef57ed9e7fff75ebf6cf3fffaeedffff7fff5ddbffff7e66dbf2addaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef7003dbeef81edf77c0efbbffbe000edf5c0001df7bdffc001df7bdffc001f7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w49 : Nat × Nat × Nat × Nat × Nat := (pat49,0x0,0x0,0x0,0)
def pat50 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffc000000000000000000000000000000000000fffffff00000fffff0001b35ccd732e6e77e24444c28af84898515f09586b5f11f198edc6261dc6b130ee355857c275f1800080bc108012bc23c308012bc23c30af0c0000000000000000000000000000000000000000000000000000000000000000fffffcb7ffffbfffff2dfffff96fffffcb7fffeffff4ab7fe4d7fffa35bff26bfffc99dff977fffdbbbff257ffffbf96ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffe0c041c001c07bc001ffdc07bc001ffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
def w50 : Nat × Nat × Nat × Nat × Nat := (pat50,0x0,0x0,0x0,0)
def pat51 : Nat := 0x1ffffffefffff7ffffff80000001ffffffe00001ffffffeffffe0000000000007ffffff80000fffffff7fffe0000000013b5a8443ac6d47566676f2eceeca98551d99dd639db9db14a927b59db514006481d506aa59ab1530aa3733bac737737618a033673662cda80000000000000000000000000000000000000000000000000000000000000000fffff3c7ffffbffffcf1fffcc78ffffebc7fea4fffcffc7ffff7ff87fa3fafb3fff3fe9fa7a7ffd7fd3ffff7f2f53e78ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbde0077c0ef80003e000edf5ddffddf7bdffdffddf03dffc001f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
def w51 : Nat × Nat × Nat × Nat × Nat := (pat51,0x0,0x0,0x0,0)
def pat52 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffc000000000000fffffff7ffff000000000000000000000000000000001b35ced7b2e4e67e85544c088f90cde199f6118621f41f41aedd62619c639bccf391847d061f4088c113cc000003c83c8230c43d83d800f400000000000000000000000000000000000000000000000000000000000000000fffffe67ffffbfffff99fffffccfffffe67fffefffff067ffe07ffff9f3ffffbffff0f1ffcc7fffe1e3ff8e7ff8e3fccddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf5ddffc00000000001df7bdffdffc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0000
def w52 : Nat × Nat × Nat × Nat × Nat := (pat52,0x0,0x0,0x0,0)
def pat53 : Nat := 0x7ffffffbffffffdffffffeffffdffffffeffffefffffff7ffff0000000000000000000000000000000019b4e6d39024621f8332230443f04460887e0000007c07c1eedf73799e739bccf391843f060fc19bc331fc230c41f81f8230c41f81f8007c00000000000000000000000000000000000000000000000000000000000000000fffe0fe7fff03fcffff9fe7fffcff3fffe7fffeff3fffe7ffff7f9ffff3ffffbf0ffff1cffc7e1fffe38ffe71ffe39fcddaf76bdd7b7bbffbbbb7d777ff76faeeffe00000000000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf7bdffdffddf7bdffdffc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0000
def w53 : Nat × Nat × Nat × Nat × Nat := (pat53,0x0,0x0,0x0,0)
def pat54 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffdffffffe00000fffffff000007ffffffbfffe000000000000000000001bb5ced73af4e67fc7476e888fd8edd111fd19e721fe1fe1eedc7b759c63dbace319e67fc61fe1daa003ea32ca03ec3ec32ca03f43f430ff00000000000000000000000000000000000000000000000000000000000000000fffffc17ffffbfffff05fffff82fffffc17fffeffffee17ff187ffff1cbff8c3fffeccdffff7fff911bff497ff49bf82ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffeedf000001df780000001df780000001f7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f000f000f00
def w54 : Nat × Nat × Nat × Nat × Nat := (pat54,0x0,0x0,0x0,0)
def pat55 : Nat := 0x1ffffffefffff7ffffffbffffffdffffffeffffc0000000000000000000000007ffffff80000fffffff7fffe000000001b35ccd73ae6f67e64454c2a8f8ca98551f19dd639f39f318edc6a61dd63530eeb1dd47ca79f30400883c318a033c73c618a033c73c62cf280000000000000000000000000000000000000000000000000000000000000000fffffd47ffffbfffff51fffffa8fffffd47fffeffff8d47fe967fffc5a3ff4b3fffeee9ffaa7fffddd3ffff7ff253fa8ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbdedf77deefbbffbeffee005c0001df03dffc001df03dffc001f0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c
def w55 : Nat × Nat × Nat × Nat × Nat := (pat55,0x0,0x0,0x0,0)
def pat56 : Nat := 0x1ffffffe000007ffffffbffffffdffffffeffffdffffffe00000fffffff000007ffffffbfffefffffff00000fffff0001bb4ced33ab6635fe7076aa02bdced54057d9d65957f17f9eedc7b75dc6bdbaee35de77fe75ff9daa80beb3acb2bee3ef3acb2bf63f73affc0000000000000000000000000000000000000000000000000000000000000000ffdddcb7eaaebf1fff2df8fff96fc7ffcb7fffefc7feeb55f5d773ff3daafaebadfedddffff75bfdbba6f6d7ffffa396ddaf76bdd7b7bbffb83b7d0700076fa0e000efbde000ffef76fbdbeefbdedf77deefbbffbeffeedf41c001df7bc001ffddf7bc001ffdf7ff0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a
def w56 : Nat × Nat × Nat × Nat × Nat := (pat56,0x0,0x0,0x0,0)
def pat57 : Nat := 0x1ffffffe0000000000003ffffffdffffffe00001ffffffe00000fffffff7ffff7ffffffbfffefffffff7fffe000000000a900ed2ba96504de7176aa209dced74c93f9d75193f93f0e6493914c903daeeda9d725be596f1dae992ef3aea32ef2ee3bee72ff2fe3cbf80000000000000000000000000000000000000000000000000000000000000000fbdfeb739cff386ffaddf37ff6ef9bffb739dfcbdbeff739dfe57df7dfbffffabefbefdffff57df7dfbffff1ceef8d6edd8076bdd7b780003bbb7d7000076faeeffeefbdeffe000f76fbdbeef81edf77deefbbffbe000edf5ddffddf7bdffc001df7bdffdffdf7ff0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c
def w57 : Nat × Nat × Nat × Nat × Nat := (pat57,0x0,0x0,0x0,0)
def pat58 : Nat := 0x7ffffffbffffffc000000000001ffffffeffffefffffff7ffff000000000000fffffff00000fffff00019a4a69280020119a3322324637444648c6e8400946d06d9ecdb5359525a9aca92c40133214cd99bcb39bd2b0d69ba1bb2b0d69ba1bb0a6cc0000000000000000000000000000000000000000000000000000000000000000d3ff57f65ff6bedffdfdf6ffefed37fcff65fd6bf7dfff7ffff5fbefffbffff8f9e7ffcdd7f5fbdfff9adff7ffff9afeddaf76bc103038003bbb7d777ff76faeeffee03de000ffef76fbdbeefbdedf77dee038003effeedf5ddffddf7bdffdffddf7bdffdffdf7ff0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a
def w58 : Nat × Nat × Nat × Nat × Nat := (pat58,0x0,0x0,0x0,0)
def pat59 : Nat := 0x7ffffffbffffffdffffffe00001ffffffeffffefffffff7ffff7ffffff80000fffffff7fffe0000000019b4a6d29806501de333232643fc6464c87f8c50187f87f1eedb7b59db53daceda9d503ba58ef1dbcbb1ff3bac71ff1fe3bac71ff1fe2c7e80000000000000000000000000000000000000000000000000000000000000000e3ffa3e69ffb3eeffcf9f77fe7cfbbfebe69fe4bfbcffe7ffff5fde7ff3ffffafef3ff8ee7e5fdd7ff3ffff35aff1c7cddaf76bdc03780003bbb7d777ff76faeeffeef81effe000f76fbdbeefbdedf77deef80003e000edf5ddffddf7bdffdffddf7bdffdffdf0000f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c
def w59 : Nat × Nat × Nat × Nat × Nat := (pat59,0x0,0x0,0x0,0)
def pat60 : Nat := 0x1ffffffefffff7ffffff80000000000000000001ffffffeffffe000000000000000000000000fffffff00000fffff00013a5a80422c2857126666f2cee64898515c89586b5c91c99489253595258000200440162215899130a2b312b0d6b3233308012b223230ac8c0000000000000000000000000000000000000000000000000000000000000000fffff7b7ffffbffffdedfffaaf6fffd4fb7fe56fffdffb7ffff7ff4ff5bf9f6bffa7f9df9777ffdffbbf9f57ffffbef6ddaf76bdd7b7bbffbbbb7d777ff76faeeffeefbdeffeffef76fbdbeefbc0c0701ee038003effeedf5ddffddf7bdffdffdc07bc001ffdf7ff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a
def w60 : Nat × Nat × Nat × Nat × Nat := (pat60,0x0,0x0,0x0,0)
def pat61 : Nat := 0x1ffffffe000007ffffffbffffffdffffffeffffdffffffe00000fffffff7ffff7ffffffbfffe000000000000000000001bb4ced3bab4625fc7176a800bd8ed70897f1965017e17e1eedd7b759c63dbecf399e67fc61fe1dae113ee32ca03ec3ec33ce43fc3fc30ff00000000000000000000000000000000000000000000000000000000000000000ffdfce77f8fc3f4fff9dfa7ffcefd3ffe77fffefd3ffe771ff8779ff9fbffffbbcffcfdffff671ff1facfcf59fcfa9ceddaf76bdd7b7bbffbbbb7c0000076faeeffeefbc0000000f76fbdbeefbdedf77deefbbffbeffeedf5ddffddf780000001df7bdffdffdf7ff0f0f0f0f0f0f0f0f0f0f0f000f0f0f000f0f0f0f0f0f0f0f0f0f0f000f0f0f00
def w61 : Nat × Nat × Nat × Nat × Nat := (pat61,0x0,0x0,0x0,0)
def pat62 : Nat := 0x1ffffffe000007ffffff80000000000000000001ffffffeffffefffffff000007ffffffbfffefffffff00000fffff00013a4aa002a920151e7276ba46a7ced54054d9d65954f14f968925b5d5258c8a2004c6363e158f9dbaa2b3b3bcf6b3e33f3acb2b363373acfc0000000000000000000000000000000000000000000000000000000000000000fbfddfb55faebe9fffeda4ffbf6b27f7fb55f7ebe7fffb7ffff5f3fffd9adfeaedfffddffff5dbfffb96bfd7ffff93f6ddaf7081d7b038003bbb7d777ff76fa0e000efbde000ffef76fbdbeefbdedf701eefbbffbeffeedf5ddffddf7bdffdffddf7bc001ffdf7ff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a
def w62 : Nat × Nat × Nat × Nat × Nat := (pat62,0x0,0x0,0x0,0)
def pat63 : Nat := 0xf889481100041008e2048047102201270110938883e4a100808421f21480404208f888d1f970106111802010844981021c007001d780000000030000000060000000e03c0000000f0003dbe0001edf0000efbbff800000c0000001c0780000001c0780000001f7ff0f000f000f000f000a000a000a000a000f000f000f000f000a000a000a000a00
def w63 : Nat × Nat × Nat × Nat × Nat := (pat63,0x20000010040100020004200000008000,0x0,0x20000010040100020004200000008000,0)
def zz0 : Nat := 0x1294a5194e7294a739ca7394a32846318c611
def zz1 : Nat := 0x139ca729ce5294a539ca528ca328c6308c611
def zz2 : Nat := 0x1194a5194a518c6739ca7394a32842318c611
def zz3 : Nat := 0x1394e729ca7294a529467394a328c6118c611
def zz4 : Nat := 0x128ca5194a7294a529467394a32846118c611
def zz5 : Nat := 0x1394a729ca5294a32946528ca328c6108c611
def zz6 : Nat := 0x128c65194a5294a32946528ca32846108c611
def zz7 : Nat := 0x129465194e5294a539ca528ca32846308c611
def zz8 : Nat := 0x128c6519ca5294e3294a5294a53846108c631
def zz9 : Nat := 0x1294a5094e728ca7394a7294631846318c211
def zz10 : Nat := 0x1394a71a4a528ce328ca51946528c6108c231
def zz11 : Nat := 0x1194a519ca518ca739ce739ca53842318c631
def zz12 : Nat := 0x129ca719ca318465394a518c6318c2308c211
def zz13 : Nat := 0x1294a3194e7194a729ca53946128463184611
def zz14 : Nat := 0x118ca519c6518ca5294a739ca53842118c631
def zz15 : Nat := 0x128ca5094a728ca528c67294631846118c211
def zz16 : Nat := 0x129ca729ca318c6539ca528ca328c2308c611
def zz17 : Nat := 0x119465194a318c6539ca528ca32842308c611
def zz18 : Nat := 0x129465094e528ca5394a518c631846308c211
def zz19 : Nat := 0x118ca51946518c6529467394a32842118c611
def zz20 : Nat := 0x1294e729c6518c6529467394a328c2118c611
def zz21 : Nat := 0x11946519ca318ca539ce5294a53842308c631
def zz22 : Nat := 0x12946509ce528ce5394e5194652846308c231
def zz23 : Nat := 0x128ca509ca728ce528ca729c652846118c231
def zz24 : Nat := 0x1294e719c651846528c672946318c2118c211
def zz25 : Nat := 0x118c6519c6318ca3294a5294a53842108c631
def zz26 : Nat := 0x1294a729c6318c632946528ca328c2108c611
def zz27 : Nat := 0x139ca529ce5194a529ca328c6128c63084611
def zz28 : Nat := 0x128c6509ca528ce328ca5194652846108c231
def zz29 : Nat := 0x11946509ca3184a5394e5194652842308c231
def zz30 : Nat := 0x129ce529ca508c6729ca53946128c23184611
def zz31 : Nat := 0x139ca719ce528ca5394a518c6318c6308c211
def zz32 : Nat := 0x118ca509c65184a528ca729c652842118c231
def zz33 : Nat := 0x1394e529ca7194a5194653946128c61184611
def zz34 : Nat := 0x1394a719ca528ca328c6518c6318c6108c211
def zz35 : Nat := 0x1394e719ca728ca528c672946318c6118c211
def zz36 : Nat := 0x1294a52a46308ca3194a32946338c21084631
def zz37 : Nat := 0x128c6319ca5194e3194a32946338461084631
def zz38 : Nat := 0x129463194e5194a529ca328c6128463084611
def zz39 : Nat := 0x1294a72a46318ca3294a5294a538c2108c631
def zz40 : Nat := 0x118ca319c6508ca5194a539c6338421184631
def zz41 : Nat := 0x1194a5094a518467394a7294631842318c211
def zz42 : Nat := 0x1294a71a463184a328ca51946528c2108c231
def zz43 : Nat := 0x11946319ca308ca529ce32946338423084631
def zz44 : Nat := 0x128ca3194a7194a5194653946128461184611
def zz45 : Nat := 0x1194a509ca5184a7394e729c652842318c231
def zz46 : Nat := 0x129ca52a4a308ca529ce32946338c23084631
def zz47 : Nat := 0x1194a3194a508c6729ca53946128423184611
def zz48 : Nat := 0x1394e519ca718ca518c652942118c61184211
def zz49 : Nat := 0x1394a529ca5194a31946328c6128c61084611
def zz50 : Nat := 0x12946319ce5194e529ce32946338463084631
def zz51 : Nat := 0x129ce719ca518467394a72946318c2318c211
def zz52 : Nat := 0x1294a3094e718ca7294a52942118463184211
def zz53 : Nat := 0x1194a309ca5084a7294e529c2328423184231
def zz54 : Nat := 0x1394a52a4a5194e3194a32946338c61084631
def zz55 : Nat := 0x1194a319ca508ca729ce539c6338423184631
def zz56 : Nat := 0x1294e71a465184a528ca729c6528c2118c231
def zz57 : Nat := 0x1294e52a46508ca5194a539c6338c21184631
def zz58 : Nat := 0x129ca529ca308c6529ca328c6128c23084611
def zz59 : Nat := 0x128ca309ca718ce518ca529c2328461184231
def zz60 : Nat := 0x129ca51a4a3084a5294e31942328c23084231
def zz61 : Nat := 0x139ca519ce518ca5294a318c2118c63084211
def zz62 : Nat := 0x12946309ce518ce5294e31942328463084231
def zz63 : Nat := 0x1294e51a465084a518ca529c2328c21184231
def zz64 : Nat := 0x129ce519ca508467294a52942118c23184211
def zz65 : Nat := 0x139ce519ce718ca7294a52942118c63184211
def zz66 : Nat := 0x128ca319ca7194e5194a539c6338461184631
def zz67 : Nat := 0x1394a51a4a518ce318ca31942328c61084231
def zz68 : Nat := 0x1294e529c6508c65194653946128c21184611
def zz69 : Nat := 0x129ca71a4a3184a5394e51946528c2308c231
def zz70 : Nat := 0x1294a3194e7294a739ca7394a32846318c611
def zz71 : Nat := 0x1294a309ce718ce7294e529c2328463184231
def zz72 : Nat := 0x1294a5194e7294a739ca7394a31846318c611
def zz73 : Nat := 0x12946319ce5294e539ce5294a53846308c631
def zz74 : Nat := 0x1394e51a4a718ce518ca529c2328c61184231
def zz75 : Nat := 0x1394e729ca7294a529467394a318c6118c611
def zz76 : Nat := 0x129ce51a4a5084a7294e529c2328c23184231
def zz77 : Nat := 0x128ca319ca7294e5294a739ca53846118c631
def zz78 : Nat := 0x1294a309ce728ce7394e729c652846318c231
def zz79 : Nat := 0x139ca729ce5294a539ca528ca318c6308c611
def zz80 : Nat := 0x129ce729ca518c6739ca7394a318c2318c611
def zz81 : Nat := 0x139ca51a4e518ce5294e31942328c63084231
def zz82 : Nat := 0x139ce529ce7194a729ca53946118c63184611
def zz83 : Nat := 0x1194a319ca518ca739ce739ca53842318c631
def zz84 : Nat := 0x1294a508ce728ca7394a7294631846318c211
def zz85 : Nat := 0x128c2519ca5294e3294a5294a53846108c631
def zz86 : Nat := 0x12846519ca5294e3294a5294a53846108c631
def zz87 : Nat := 0x1294a72a46318ca1294a5294a538c2108c631
def zz88 : Nat := 0x128c6519ca5294e1294a5294a53846108c631
def zz89 : Nat := 0x129ce529ca508c2729ca53946128c23184611
def zz90 : Nat := 0x129425194e5294a539ca528ca32846308c611
def zz91 : Nat := 0x1294e729c6518c2529467394a328c2118c611
def zz92 : Nat := 0x129ca729ca318c6539ca5284a328c2308c611
def zz93 : Nat := 0x129ca52a4a308ca529ce12946338c23084631
def zz94 : Nat := 0x1294a318ce7194a729ca53946128463184611
def zz95 : Nat := 0x139ca719ce528ca5394a51846318c6308c211
def e0 : Key := (1,12,11,1,zz0,[w0, w1, w2, w3, w4, w5, w6])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found0 : entry rl rm0 rg 13 e0 = false := by decide +kernel
def e1 : Key := (1,12,11,1,zz0,[w7, w0, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found1 : entry rl rm0 rg 13 e1 = false := by decide +kernel
def e2 : Key := (1,12,11,1,zz1,[w1, w2, w3, w4, w10, w5, w6])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found2 : entry rl rm0 rg 13 e2 = false := by decide +kernel
def e3 : Key := (1,12,11,1,zz2,[w0, w1, w2, w11, w3, w4, w5, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found3 : entry rl rm0 rg 13 e3 = false := by decide +kernel
def e4 : Key := (1,12,11,1,zz3,[w1, w2, w3, w12, w4, w5, w6])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found4 : entry rl rm0 rg 13 e4 = false := by decide +kernel
def e5 : Key := (1,12,11,1,zz0,[w7, w1, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found5 : entry rl rm0 rg 13 e5 = false := by decide +kernel
def e6 : Key := (1,12,11,1,zz4,[w13, w0, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found6 : entry rl rm0 rg 13 e6 = false := by decide +kernel
def e7 : Key := (1,12,11,1,zz5,[w1, w2, w3, w14, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found7 : entry rl rm0 rg 13 e7 = false := by decide +kernel
def e8 : Key := (1,12,11,1,zz6,[w0, w1, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found8 : entry rl rm0 rg 13 e8 = false := by decide +kernel
def e9 : Key := (1,12,11,1,zz2,[w7, w1, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found9 : entry rl rm0 rg 13 e9 = false := by decide +kernel
def e10 : Key := (1,12,11,1,zz7,[w0, w1, w2, w3, w4, w10, w5, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found10 : entry rl rm0 rg 13 e10 = false := by decide +kernel
def e11 : Key := (1,12,11,1,zz5,[w1, w2, w3, w14, w4, w10, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found11 : entry rl rm0 rg 13 e11 = false := by decide +kernel
def e12 : Key := (1,12,11,1,zz7,[w15, w0, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found12 : entry rl rm0 rg 13 e12 = false := by decide +kernel
def e13 : Key := (1,12,11,1,zz8,[w15, w1, w2, w3, w14, w4, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found13 : entry rl rm0 rg 13 e13 = false := by decide +kernel
def e14 : Key := (1,12,11,1,zz4,[w0, w1, w2, w3, w12, w4, w5, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found14 : entry rl rm0 rg 13 e14 = false := by decide +kernel
def e15 : Key := (1,12,11,1,zz7,[w15, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found15 : entry rl rm0 rg 13 e15 = false := by decide +kernel
def e16 : Key := (1,12,11,1,zz8,[w13, w15, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found16 : entry rl rm0 rg 13 e16 = false := by decide +kernel
def e17 : Key := (1,12,11,1,zz2,[w16, w0, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found17 : entry rl rm0 rg 13 e17 = false := by decide +kernel
def e18 : Key := (1,12,11,1,zz9,[w0, w1, w2, w3, w4, w5, w6, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found18 : entry rl rm0 rg 13 e18 = false := by decide +kernel
def e19 : Key := (1,12,11,1,zz10,[w1, w2, w3, w14, w17, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found19 : entry rl rm0 rg 13 e19 = false := by decide +kernel
def e20 : Key := (1,12,11,1,zz5,[w1, w2, w3, w14, w12, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found20 : entry rl rm0 rg 13 e20 = false := by decide +kernel
def e21 : Key := (1,12,11,1,zz7,[w15, w1, w2, w3, w4, w10, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found21 : entry rl rm0 rg 13 e21 = false := by decide +kernel
def e22 : Key := (1,12,11,1,zz10,[w1, w2, w3, w14, w4, w18, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found22 : entry rl rm0 rg 13 e22 = false := by decide +kernel
def e23 : Key := (1,12,11,1,zz4,[w13, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found23 : entry rl rm0 rg 13 e23 = false := by decide +kernel
def e24 : Key := (1,12,11,1,zz5,[w1, w2, w3, w12, w4, w10, w5, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found24 : entry rl rm0 rg 13 e24 = false := by decide +kernel
def e25 : Key := (1,12,11,1,zz8,[w13, w1, w2, w3, w14, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found25 : entry rl rm0 rg 13 e25 = false := by decide +kernel
def e26 : Key := (1,12,11,1,zz10,[w1, w2, w3, w17, w4, w18, w5, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found26 : entry rl rm0 rg 13 e26 = false := by decide +kernel
def e27 : Key := (1,12,11,1,zz11,[w16, w7, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found27 : entry rl rm0 rg 13 e27 = false := by decide +kernel
def e28 : Key := (1,12,11,1,zz2,[w16, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found28 : entry rl rm0 rg 13 e28 = false := by decide +kernel
def e29 : Key := (1,12,11,1,zz6,[w13, w1, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found29 : entry rl rm0 rg 13 e29 = false := by decide +kernel
def e30 : Key := (1,12,11,1,zz12,[w1, w2, w11, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found30 : entry rl rm0 rg 13 e30 = false := by decide +kernel
def e31 : Key := (1,12,11,1,zz13,[w7, w0, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found31 : entry rl rm0 rg 13 e31 = false := by decide +kernel
def e32 : Key := (1,12,11,1,zz14,[w16, w1, w2, w19, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found32 : entry rl rm0 rg 13 e32 = false := by decide +kernel
def e33 : Key := (1,12,11,1,zz4,[w13, w1, w2, w3, w12, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found33 : entry rl rm0 rg 13 e33 = false := by decide +kernel
def e34 : Key := (1,12,11,1,zz15,[w0, w1, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found34 : entry rl rm0 rg 13 e34 = false := by decide +kernel
def e35 : Key := (1,12,11,1,zz8,[w7, w1, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found35 : entry rl rm0 rg 13 e35 = false := by decide +kernel
def e36 : Key := (1,12,11,1,zz16,[w1, w2, w20, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found36 : entry rl rm0 rg 13 e36 = false := by decide +kernel
def e37 : Key := (1,12,11,1,zz14,[w7, w1, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found37 : entry rl rm0 rg 13 e37 = false := by decide +kernel
def e38 : Key := (1,12,11,1,zz17,[w15, w1, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found38 : entry rl rm0 rg 13 e38 = false := by decide +kernel
def e39 : Key := (1,12,11,1,zz18,[w0, w1, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found39 : entry rl rm0 rg 13 e39 = false := by decide +kernel
def e40 : Key := (1,12,11,1,zz19,[w0, w1, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found40 : entry rl rm0 rg 13 e40 = false := by decide +kernel
def e41 : Key := (1,12,11,1,zz19,[w13, w1, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found41 : entry rl rm0 rg 13 e41 = false := by decide +kernel
def e42 : Key := (1,12,11,1,zz20,[w1, w2, w19, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found42 : entry rl rm0 rg 13 e42 = false := by decide +kernel
def e43 : Key := (1,12,11,1,zz7,[w7, w1, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found43 : entry rl rm0 rg 13 e43 = false := by decide +kernel
def e44 : Key := (1,12,11,1,zz6,[w15, w1, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found44 : entry rl rm0 rg 13 e44 = false := by decide +kernel
def e45 : Key := (1,12,11,1,zz21,[w7, w1, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found45 : entry rl rm0 rg 13 e45 = false := by decide +kernel
def e46 : Key := (1,12,11,1,zz22,[w7, w1, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found46 : entry rl rm0 rg 13 e46 = false := by decide +kernel
def e47 : Key := (1,12,11,1,zz23,[w13, w1, w2, w3, w17, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found47 : entry rl rm0 rg 13 e47 = false := by decide +kernel
def e48 : Key := (1,12,11,1,zz9,[w7, w1, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found48 : entry rl rm0 rg 13 e48 = false := by decide +kernel
def e49 : Key := (1,12,11,1,zz22,[w15, w1, w2, w3, w4, w18, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found49 : entry rl rm0 rg 13 e49 = false := by decide +kernel
def e50 : Key := (1,12,11,1,zz16,[w1, w2, w20, w3, w4, w10, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found50 : entry rl rm0 rg 13 e50 = false := by decide +kernel
def e51 : Key := (1,12,11,1,zz17,[w0, w1, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found51 : entry rl rm0 rg 13 e51 = false := by decide +kernel
def e52 : Key := (1,12,11,1,zz23,[w7, w1, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found52 : entry rl rm0 rg 13 e52 = false := by decide +kernel
def e53 : Key := (1,12,11,1,zz24,[w1, w2, w11, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found53 : entry rl rm0 rg 13 e53 = false := by decide +kernel
def e54 : Key := (1,12,11,1,zz23,[w13, w21, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found54 : entry rl rm0 rg 13 e54 = false := by decide +kernel
def e55 : Key := (1,12,11,1,zz19,[w16, w1, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found55 : entry rl rm0 rg 13 e55 = false := by decide +kernel
def e56 : Key := (1,12,11,1,zz22,[w15, w21, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found56 : entry rl rm0 rg 13 e56 = false := by decide +kernel
def e57 : Key := (1,12,11,1,zz25,[w16, w1, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found57 : entry rl rm0 rg 13 e57 = false := by decide +kernel
def e58 : Key := (1,12,11,1,zz26,[w1, w2, w11, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found58 : entry rl rm0 rg 13 e58 = false := by decide +kernel
def e59 : Key := (1,12,11,1,zz21,[w16, w1, w2, w20, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found59 : entry rl rm0 rg 13 e59 = false := by decide +kernel
def e60 : Key := (1,12,11,1,zz13,[w7, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found60 : entry rl rm0 rg 13 e60 = false := by decide +kernel
def e61 : Key := (1,12,11,1,zz27,[w1, w22, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found61 : entry rl rm0 rg 13 e61 = false := by decide +kernel
def e62 : Key := (1,12,11,1,zz28,[w15, w1, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found62 : entry rl rm0 rg 13 e62 = false := by decide +kernel
def e63 : Key := (1,12,11,1,zz21,[w15, w1, w2, w20, w3, w4, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found63 : entry rl rm0 rg 13 e63 = false := by decide +kernel
def e64 : Key := (1,12,11,1,zz29,[w16, w1, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found64 : entry rl rm0 rg 13 e64 = false := by decide +kernel
def e65 : Key := (1,12,11,1,zz30,[w1, w23, w2, w11, w3, w4, w5, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found65 : entry rl rm0 rg 13 e65 = false := by decide +kernel
def e66 : Key := (1,12,11,1,zz31,[w1, w2, w3, w4, w10, w5, w6, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found66 : entry rl rm0 rg 13 e66 = false := by decide +kernel
def e67 : Key := (1,12,11,1,zz20,[w1, w2, w19, w11, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found67 : entry rl rm0 rg 13 e67 = false := by decide +kernel
def e68 : Key := (1,12,11,1,zz32,[w16, w1, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found68 : entry rl rm0 rg 13 e68 = false := by decide +kernel
def e69 : Key := (1,12,11,1,zz33,[w1, w24, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found69 : entry rl rm0 rg 13 e69 = false := by decide +kernel
def e70 : Key := (1,12,11,1,zz4,[w7, w1, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found70 : entry rl rm0 rg 13 e70 = false := by decide +kernel
def e71 : Key := (1,12,11,1,zz2,[w16, w1, w2, w11, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found71 : entry rl rm0 rg 13 e71 = false := by decide +kernel
def e72 : Key := (1,12,11,1,zz20,[w1, w2, w19, w3, w12, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found72 : entry rl rm0 rg 13 e72 = false := by decide +kernel
def e73 : Key := (1,12,11,1,zz26,[w1, w2, w19, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found73 : entry rl rm0 rg 13 e73 = false := by decide +kernel
def e74 : Key := (1,12,11,1,zz34,[w1, w2, w3, w12, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found74 : entry rl rm0 rg 13 e74 = false := by decide +kernel
def e75 : Key := (1,12,11,1,zz31,[w1, w2, w3, w4, w18, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found75 : entry rl rm0 rg 13 e75 = false := by decide +kernel
def e76 : Key := (1,12,11,1,zz33,[w1, w24, w2, w3, w12, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found76 : entry rl rm0 rg 13 e76 = false := by decide +kernel
def e77 : Key := (1,12,11,1,zz35,[w1, w2, w3, w12, w4, w5, w6, w8])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found77 : entry rl rm0 rg 13 e77 = false := by decide +kernel
def e78 : Key := (1,12,11,1,zz30,[w1, w25, w2, w11, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found78 : entry rl rm0 rg 13 e78 = false := by decide +kernel
def e79 : Key := (1,12,11,1,zz16,[w1, w2, w20, w11, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found79 : entry rl rm0 rg 13 e79 = false := by decide +kernel
def e80 : Key := (1,12,11,1,zz23,[w21, w1, w2, w3, w17, w4, w5, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found80 : entry rl rm0 rg 13 e80 = false := by decide +kernel
def e81 : Key := (1,12,11,1,zz14,[w13, w1, w2, w19, w3, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found81 : entry rl rm0 rg 13 e81 = false := by decide +kernel
def e82 : Key := (1,12,11,1,zz36,[w1, w25, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found82 : entry rl rm0 rg 13 e82 = false := by decide +kernel
def e83 : Key := (1,12,11,1,zz35,[w1, w2, w3, w17, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found83 : entry rl rm0 rg 13 e83 = false := by decide +kernel
def e84 : Key := (1,12,11,1,zz26,[w1, w2, w20, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found84 : entry rl rm0 rg 13 e84 = false := by decide +kernel
def e85 : Key := (1,12,11,1,zz25,[w13, w1, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found85 : entry rl rm0 rg 13 e85 = false := by decide +kernel
def e86 : Key := (1,12,11,1,zz37,[w7, w1, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found86 : entry rl rm0 rg 13 e86 = false := by decide +kernel
def e87 : Key := (1,12,11,1,zz17,[w16, w1, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found87 : entry rl rm0 rg 13 e87 = false := by decide +kernel
def e88 : Key := (1,12,11,1,zz38,[w0, w1, w22, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found88 : entry rl rm0 rg 13 e88 = false := by decide +kernel
def e89 : Key := (1,12,11,1,zz22,[w21, w1, w2, w3, w4, w18, w5, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found89 : entry rl rm0 rg 13 e89 = false := by decide +kernel
def e90 : Key := (1,12,11,1,zz39,[w1, w2, w19, w20, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found90 : entry rl rm0 rg 13 e90 = false := by decide +kernel
def e91 : Key := (1,12,11,1,zz40,[w13, w1, w25, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found91 : entry rl rm0 rg 13 e91 = false := by decide +kernel
def e92 : Key := (1,12,11,1,zz27,[w1, w22, w2, w3, w4, w10, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found92 : entry rl rm0 rg 13 e92 = false := by decide +kernel
def e93 : Key := (1,12,11,1,zz41,[w16, w1, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found93 : entry rl rm0 rg 13 e93 = false := by decide +kernel
def e94 : Key := (1,12,11,1,zz42,[w1, w2, w19, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found94 : entry rl rm0 rg 13 e94 = false := by decide +kernel
def e95 : Key := (1,12,11,1,zz18,[w15, w1, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found95 : entry rl rm0 rg 13 e95 = false := by decide +kernel
def e96 : Key := (1,12,11,1,zz34,[w1, w2, w3, w14, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found96 : entry rl rm0 rg 13 e96 = false := by decide +kernel
def e97 : Key := (1,12,11,1,zz41,[w21, w1, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found97 : entry rl rm0 rg 13 e97 = false := by decide +kernel
def e98 : Key := (1,12,11,1,zz34,[w1, w2, w3, w17, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found98 : entry rl rm0 rg 13 e98 = false := by decide +kernel
def e99 : Key := (1,12,11,1,zz29,[w21, w1, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found99 : entry rl rm0 rg 13 e99 = false := by decide +kernel
def e100 : Key := (0,13,11,1,zz20,[w1, w2, w26, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found100 : entry rl rm0 rg 13 e100 = false := by decide +kernel
def e101 : Key := (1,12,11,1,zz18,[w21, w1, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found101 : entry rl rm0 rg 13 e101 = false := by decide +kernel
def e102 : Key := (1,12,11,1,zz25,[w15, w1, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found102 : entry rl rm0 rg 13 e102 = false := by decide +kernel
def e103 : Key := (1,12,11,1,zz12,[w1, w2, w20, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found103 : entry rl rm0 rg 13 e103 = false := by decide +kernel
def e104 : Key := (1,12,11,1,zz42,[w1, w2, w20, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found104 : entry rl rm0 rg 13 e104 = false := by decide +kernel
def e105 : Key := (1,12,11,1,zz24,[w1, w2, w19, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found105 : entry rl rm0 rg 13 e105 = false := by decide +kernel
def e106 : Key := (1,12,11,1,zz43,[w15, w1, w25, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found106 : entry rl rm0 rg 13 e106 = false := by decide +kernel
def e107 : Key := (1,12,11,1,zz44,[w13, w1, w23, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found107 : entry rl rm0 rg 13 e107 = false := by decide +kernel
def e108 : Key := (1,12,11,1,zz45,[w7, w1, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found108 : entry rl rm0 rg 13 e108 = false := by decide +kernel
def e109 : Key := (1,12,11,1,zz46,[w1, w22, w2, w20, w3, w4, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found109 : entry rl rm0 rg 13 e109 = false := by decide +kernel
def e110 : Key := (1,12,11,1,zz28,[w13, w1, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found110 : entry rl rm0 rg 13 e110 = false := by decide +kernel
def e111 : Key := (1,12,11,1,zz47,[w7, w1, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found111 : entry rl rm0 rg 13 e111 = false := by decide +kernel
def e112 : Key := (1,12,11,1,zz48,[w1, w23, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found112 : entry rl rm0 rg 13 e112 = false := by decide +kernel
def e113 : Key := (1,12,11,1,zz9,[w21, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found113 : entry rl rm0 rg 13 e113 = false := by decide +kernel
def e114 : Key := (1,12,11,1,zz49,[w1, w23, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found114 : entry rl rm0 rg 13 e114 = false := by decide +kernel
def e115 : Key := (1,12,11,1,zz50,[w7, w1, w22, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found115 : entry rl rm0 rg 13 e115 = false := by decide +kernel
def e116 : Key := (1,12,11,1,zz45,[w16, w1, w2, w27, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found116 : entry rl rm0 rg 13 e116 = false := by decide +kernel
def e117 : Key := (1,12,11,1,zz44,[w0, w1, w24, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found117 : entry rl rm0 rg 13 e117 = false := by decide +kernel
def e118 : Key := (1,12,11,1,zz51,[w1, w2, w27, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found118 : entry rl rm0 rg 13 e118 = false := by decide +kernel
def e119 : Key := (1,12,11,1,zz32,[w21, w1, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found119 : entry rl rm0 rg 13 e119 = false := by decide +kernel
def e120 : Key := (1,12,11,1,zz36,[w1, w22, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found120 : entry rl rm0 rg 13 e120 = false := by decide +kernel
def e121 : Key := (1,12,11,1,zz52,[w21, w1, w23, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found121 : entry rl rm0 rg 13 e121 = false := by decide +kernel
def e122 : Key := (1,12,11,1,zz53,[w21, w1, w25, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found122 : entry rl rm0 rg 13 e122 = false := by decide +kernel
def e123 : Key := (1,12,11,1,zz54,[w1, w24, w22, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found123 : entry rl rm0 rg 13 e123 = false := by decide +kernel
def e124 : Key := (1,12,11,1,zz38,[w7, w1, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found124 : entry rl rm0 rg 13 e124 = false := by decide +kernel
def e125 : Key := (1,12,11,1,zz55,[w16, w7, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found125 : entry rl rm0 rg 13 e125 = false := by decide +kernel
def e126 : Key := (0,13,11,1,zz13,[w28, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found126 : entry rl rm0 rg 13 e126 = false := by decide +kernel
def e127 : Key := (0,13,11,1,zz56,[w1, w2, w29, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found127 : entry rl rm0 rg 13 e127 = false := by decide +kernel
def e128 : Key := (1,12,11,1,zz40,[w7, w1, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found128 : entry rl rm0 rg 13 e128 = false := by decide +kernel
def e129 : Key := (1,12,11,1,zz55,[w7, w1, w25, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found129 : entry rl rm0 rg 13 e129 = false := by decide +kernel
def e130 : Key := (1,12,11,1,zz15,[w13, w1, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found130 : entry rl rm0 rg 13 e130 = false := by decide +kernel
def e131 : Key := (1,12,11,1,zz30,[w1, w25, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found131 : entry rl rm0 rg 13 e131 = false := by decide +kernel
def e132 : Key := (1,12,11,1,zz30,[w1, w25, w23, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found132 : entry rl rm0 rg 13 e132 = false := by decide +kernel
def e133 : Key := (1,12,11,1,zz57,[w1, w24, w2, w19, w3, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found133 : entry rl rm0 rg 13 e133 = false := by decide +kernel
def e134 : Key := (1,12,11,1,zz49,[w1, w24, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found134 : entry rl rm0 rg 13 e134 = false := by decide +kernel
def e135 : Key := (1,12,11,1,zz58,[w1, w25, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found135 : entry rl rm0 rg 13 e135 = false := by decide +kernel
def e136 : Key := (1,12,11,1,zz47,[w0, w1, w25, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found136 : entry rl rm0 rg 13 e136 = false := by decide +kernel
def e137 : Key := (1,12,11,1,zz59,[w7, w1, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found137 : entry rl rm0 rg 13 e137 = false := by decide +kernel
def e138 : Key := (1,12,11,1,zz60,[w1, w25, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found138 : entry rl rm0 rg 13 e138 = false := by decide +kernel
def e139 : Key := (1,12,11,1,zz37,[w15, w1, w24, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found139 : entry rl rm0 rg 13 e139 = false := by decide +kernel
def e140 : Key := (1,12,11,1,zz38,[w15, w1, w23, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found140 : entry rl rm0 rg 13 e140 = false := by decide +kernel
def e141 : Key := (1,12,11,1,zz61,[w1, w23, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found141 : entry rl rm0 rg 13 e141 = false := by decide +kernel
def e142 : Key := (1,12,11,1,zz62,[w7, w1, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found142 : entry rl rm0 rg 13 e142 = false := by decide +kernel
def e143 : Key := (1,12,11,1,zz49,[w1, w22, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found143 : entry rl rm0 rg 13 e143 = false := by decide +kernel
def e144 : Key := (1,12,11,1,zz37,[w13, w1, w22, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found144 : entry rl rm0 rg 13 e144 = false := by decide +kernel
def e145 : Key := (1,12,11,1,zz15,[w21, w1, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found145 : entry rl rm0 rg 13 e145 = false := by decide +kernel
def e146 : Key := (1,12,11,1,zz63,[w1, w25, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found146 : entry rl rm0 rg 13 e146 = false := by decide +kernel
def e147 : Key := (1,12,11,1,zz28,[w21, w1, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found147 : entry rl rm0 rg 13 e147 = false := by decide +kernel
def e148 : Key := (1,12,11,1,zz64,[w1, w25, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found148 : entry rl rm0 rg 13 e148 = false := by decide +kernel
def e149 : Key := (1,12,11,1,zz41,[w0, w1, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found149 : entry rl rm0 rg 13 e149 = false := by decide +kernel
def e150 : Key := (1,12,11,1,zz52,[w7, w1, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found150 : entry rl rm0 rg 13 e150 = false := by decide +kernel
def e151 : Key := (1,12,11,1,zz65,[w1, w30, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found151 : entry rl rm0 rg 13 e151 = false := by decide +kernel
def e152 : Key := (1,12,11,1,zz66,[w7, w1, w24, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found152 : entry rl rm0 rg 13 e152 = false := by decide +kernel
def e153 : Key := (1,12,11,1,zz43,[w16, w1, w22, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found153 : entry rl rm0 rg 13 e153 = false := by decide +kernel
def e154 : Key := (1,12,11,1,zz67,[w1, w22, w2, w3, w17, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found154 : entry rl rm0 rg 13 e154 = false := by decide +kernel
def e155 : Key := (0,13,11,1,zz31,[w1, w2, w3, w4, w31, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found155 : entry rl rm0 rg 13 e155 = false := by decide +kernel
def e156 : Key := (0,13,11,1,zz8,[w32, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found156 : entry rl rm0 rg 13 e156 = false := by decide +kernel
def e157 : Key := (1,12,11,1,zz68,[w1, w25, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found157 : entry rl rm0 rg 13 e157 = false := by decide +kernel
def e158 : Key := (0,13,11,1,zz69,[w1, w2, w33, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found158 : entry rl rm0 rg 13 e158 = false := by decide +kernel
def e159 : Key := (1,12,11,1,zz43,[w7, w1, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found159 : entry rl rm0 rg 13 e159 = false := by decide +kernel
def e160 : Key := (1,12,11,1,zz61,[w1, w22, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found160 : entry rl rm0 rg 13 e160 = false := by decide +kernel
def e161 : Key := (1,12,11,1,zz36,[w1, w24, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found161 : entry rl rm0 rg 13 e161 = false := by decide +kernel
def e162 : Key := (0,13,11,1,zz16,[w1, w2, w34, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found162 : entry rl rm0 rg 13 e162 = false := by decide +kernel
def e163 : Key := (0,13,11,1,zz70,[w28, w7, w1, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found163 : entry rl rm0 rg 13 e163 = false := by decide +kernel
def e164 : Key := (1,12,11,1,zz13,[w7, w1, w23, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found164 : entry rl rm0 rg 13 e164 = false := by decide +kernel
def e165 : Key := (1,12,11,1,zz27,[w1, w22, w23, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found165 : entry rl rm0 rg 13 e165 = false := by decide +kernel
def e166 : Key := (0,13,11,1,zz9,[w35, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found166 : entry rl rm0 rg 13 e166 = false := by decide +kernel
def e167 : Key := (1,12,11,1,zz71,[w7, w1, w30, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found167 : entry rl rm0 rg 13 e167 = false := by decide +kernel
def e168 : Key := (1,12,11,1,zz44,[w7, w1, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found168 : entry rl rm0 rg 13 e168 = false := by decide +kernel
def e169 : Key := (0,13,11,1,zz65,[w1, w36, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found169 : entry rl rm0 rg 13 e169 = false := by decide +kernel
def e170 : Key := (0,13,11,1,zz14,[w37, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found170 : entry rl rm0 rg 13 e170 = false := by decide +kernel
def e171 : Key := (0,13,11,1,zz7,[w38, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found171 : entry rl rm0 rg 13 e171 = false := by decide +kernel
def e172 : Key := (1,12,11,1,zz45,[w21, w1, w2, w27, w3, w4, w5, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found172 : entry rl rm0 rg 13 e172 = false := by decide +kernel
def e173 : Key := (1,12,11,1,zz59,[w21, w1, w24, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found173 : entry rl rm0 rg 13 e173 = false := by decide +kernel
def e174 : Key := (0,13,11,1,zz72,[w35, w1, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found174 : entry rl rm0 rg 13 e174 = false := by decide +kernel
def e175 : Key := (1,12,11,1,zz33,[w1, w24, w23, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found175 : entry rl rm0 rg 13 e175 = false := by decide +kernel
def e176 : Key := (1,12,11,1,zz62,[w21, w1, w22, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found176 : entry rl rm0 rg 13 e176 = false := by decide +kernel
def e177 : Key := (0,13,11,1,zz51,[w1, w2, w39, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found177 : entry rl rm0 rg 13 e177 = false := by decide +kernel
def e178 : Key := (0,13,11,1,zz22,[w40, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found178 : entry rl rm0 rg 13 e178 = false := by decide +kernel
def e179 : Key := (0,13,11,1,zz73,[w41, w7, w1, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found179 : entry rl rm0 rg 13 e179 = false := by decide +kernel
def e180 : Key := (1,12,11,1,zz40,[w16, w1, w24, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found180 : entry rl rm0 rg 13 e180 = false := by decide +kernel
def e181 : Key := (1,12,11,1,zz48,[w1, w24, w2, w3, w4, w5, w6, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found181 : entry rl rm0 rg 13 e181 = false := by decide +kernel
def e182 : Key := (1,12,11,1,zz69,[w1, w2, w20, w27, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found182 : entry rl rm0 rg 13 e182 = false := by decide +kernel
def e183 : Key := (1,12,11,1,zz67,[w1, w24, w2, w3, w4, w18, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found183 : entry rl rm0 rg 13 e183 = false := by decide +kernel
def e184 : Key := (1,12,11,1,zz58,[w1, w23, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found184 : entry rl rm0 rg 13 e184 = false := by decide +kernel
def e185 : Key := (0,13,11,1,zz54,[w1, w42, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found185 : entry rl rm0 rg 13 e185 = false := by decide +kernel
def e186 : Key := (0,13,11,1,zz74,[w1, w43, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found186 : entry rl rm0 rg 13 e186 = false := by decide +kernel
def e187 : Key := (0,13,11,1,zz75,[w1, w2, w3, w44, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found187 : entry rl rm0 rg 13 e187 = false := by decide +kernel
def e188 : Key := (0,13,11,1,zz57,[w1, w45, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found188 : entry rl rm0 rg 13 e188 = false := by decide +kernel
def e189 : Key := (0,13,11,1,zz76,[w1, w46, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found189 : entry rl rm0 rg 13 e189 = false := by decide +kernel
def e190 : Key := (0,13,11,1,zz77,[w47, w7, w1, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found190 : entry rl rm0 rg 13 e190 = false := by decide +kernel
def e191 : Key := (0,13,11,1,zz27,[w1, w48, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found191 : entry rl rm0 rg 13 e191 = false := by decide +kernel
def e192 : Key := (1,12,11,1,zz52,[w0, w1, w30, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found192 : entry rl rm0 rg 13 e192 = false := by decide +kernel
def e193 : Key := (0,13,11,1,zz78,[w49, w7, w1, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found193 : entry rl rm0 rg 13 e193 = false := by decide +kernel
def e194 : Key := (0,13,11,1,zz2,[w50, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found194 : entry rl rm0 rg 13 e194 = false := by decide +kernel
def e195 : Key := (0,13,11,1,zz23,[w51, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found195 : entry rl rm0 rg 13 e195 = false := by decide +kernel
def e196 : Key := (0,13,11,1,zz21,[w52, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found196 : entry rl rm0 rg 13 e196 = false := by decide +kernel
def e197 : Key := (0,13,11,1,zz39,[w1, w2, w53, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found197 : entry rl rm0 rg 13 e197 = false := by decide +kernel
def e198 : Key := (1,12,11,1,zz74,[w1, w24, w30, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found198 : entry rl rm0 rg 13 e198 = false := by decide +kernel
def e199 : Key := (1,12,11,1,zz56,[w1, w2, w19, w27, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found199 : entry rl rm0 rg 13 e199 = false := by decide +kernel
def e200 : Key := (0,13,11,1,zz79,[w1, w2, w3, w4, w31, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found200 : entry rl rm0 rg 13 e200 = false := by decide +kernel
def e201 : Key := (1,12,11,1,zz12,[w1, w2, w27, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found201 : entry rl rm0 rg 13 e201 = false := by decide +kernel
def e202 : Key := (0,13,11,1,zz80,[w1, w2, w39, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found202 : entry rl rm0 rg 13 e202 = false := by decide +kernel
def e203 : Key := (0,13,11,1,zz55,[w54, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found203 : entry rl rm0 rg 13 e203 = false := by decide +kernel
def e204 : Key := (0,13,11,1,zz45,[w55, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found204 : entry rl rm0 rg 13 e204 = false := by decide +kernel
def e205 : Key := (0,13,11,1,zz71,[w49, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found205 : entry rl rm0 rg 13 e205 = false := by decide +kernel
def e206 : Key := (1,12,11,1,zz68,[w1, w24, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found206 : entry rl rm0 rg 13 e206 = false := by decide +kernel
def e207 : Key := (1,12,11,1,zz24,[w1, w2, w27, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found207 : entry rl rm0 rg 13 e207 = false := by decide +kernel
def e208 : Key := (0,13,11,1,zz30,[w1, w56, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found208 : entry rl rm0 rg 13 e208 = false := by decide +kernel
def e209 : Key := (1,12,11,1,zz29,[w15, w1, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found209 : entry rl rm0 rg 13 e209 = false := by decide +kernel
def e210 : Key := (0,13,11,1,zz81,[w1, w57, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found210 : entry rl rm0 rg 13 e210 = false := by decide +kernel
def e211 : Key := (1,12,11,1,zz47,[w16, w1, w23, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found211 : entry rl rm0 rg 13 e211 = false := by decide +kernel
def e212 : Key := (0,13,11,1,zz82,[w1, w36, w2, w3, w4, w5, w6, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found212 : entry rl rm0 rg 13 e212 = false := by decide +kernel
def e213 : Key := (1,12,11,1,zz48,[w1, w30, w2, w3, w12, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found213 : entry rl rm0 rg 13 e213 = false := by decide +kernel
def e214 : Key := (0,13,11,1,zz5,[w1, w2, w3, w58, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found214 : entry rl rm0 rg 13 e214 = false := by decide +kernel
def e215 : Key := (0,13,11,1,zz10,[w1, w2, w3, w59, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found215 : entry rl rm0 rg 13 e215 = false := by decide +kernel
def e216 : Key := (0,13,11,1,zz4,[w60, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found216 : entry rl rm0 rg 13 e216 = false := by decide +kernel
def e217 : Key := (1,12,11,1,zz53,[w16, w1, w30, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found217 : entry rl rm0 rg 13 e217 = false := by decide +kernel
def e218 : Key := (0,13,11,1,zz83,[w54, w7, w1, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found218 : entry rl rm0 rg 13 e218 = false := by decide +kernel
def e219 : Key := (1,12,11,1,zz61,[w1, w30, w2, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found219 : entry rl rm0 rg 13 e219 = false := by decide +kernel
def e220 : Key := (0,13,11,1,zz46,[w1, w61, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found220 : entry rl rm0 rg 13 e220 = false := by decide +kernel
def e221 : Key := (0,13,11,1,zz33,[w1, w62, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found221 : entry rl rm0 rg 13 e221 = false := by decide +kernel
def e222 : Key := (1,12,11,1,zz32,[w13, w1, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found222 : entry rl rm0 rg 13 e222 = false := by decide +kernel
def e223 : Key := (1,12,11,1,zz81,[w1, w22, w30, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found223 : entry rl rm0 rg 13 e223 = false := by decide +kernel
def e224 : Key := (0,13,11,1,zz35,[w1, w2, w3, w44, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found224 : entry rl rm0 rg 13 e224 = false := by decide +kernel
def e225 : Key := (0,13,11,1,zz50,[w41, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found225 : entry rl rm0 rg 13 e225 = false := by decide +kernel
def e226 : Key := (1,12,11,1,zz76,[w1, w30, w2, w27, w3, w4, w5, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found226 : entry rl rm0 rg 13 e226 = false := by decide +kernel
def e227 : Key := (1,12,11,1,zz58,[w1, w22, w2, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found227 : entry rl rm0 rg 13 e227 = false := by decide +kernel
def e228 : Key := (1,12,11,1,zz60,[w1, w22, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found228 : entry rl rm0 rg 13 e228 = false := by decide +kernel
def e229 : Key := (0,13,11,1,zz66,[w47, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found229 : entry rl rm0 rg 13 e229 = false := by decide +kernel
def e230 : Key := (0,13,11,1,zz84,[w35, w0, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found230 : entry rl rm0 rg 13 e230 = false := by decide +kernel
def e231 : Key := (1,12,11,1,zz53,[w7, w1, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found231 : entry rl rm0 rg 13 e231 = false := by decide +kernel
def e232 : Key := (1,12,11,1,zz42,[w1, w2, w27, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found232 : entry rl rm0 rg 13 e232 = false := by decide +kernel
def e233 : Key := (1,12,11,1,zz68,[w1, w23, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found233 : entry rl rm0 rg 13 e233 = false := by decide +kernel
def e234 : Key := (0,13,11,1,zz85,[w32, w15, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found234 : entry rl rm0 rg 13 e234 = false := by decide +kernel
def e235 : Key := (1,12,11,1,zz62,[w15, w1, w30, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found235 : entry rl rm0 rg 13 e235 = false := by decide +kernel
def e236 : Key := (0,13,11,1,zz86,[w32, w13, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found236 : entry rl rm0 rg 13 e236 = false := by decide +kernel
def e237 : Key := (0,13,11,1,zz87,[w1, w2, w53, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found237 : entry rl rm0 rg 13 e237 = false := by decide +kernel
def e238 : Key := (1,12,11,1,zz63,[w1, w30, w2, w19, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found238 : entry rl rm0 rg 13 e238 = false := by decide +kernel
def e239 : Key := (1,12,11,1,zz60,[w1, w30, w2, w20, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found239 : entry rl rm0 rg 13 e239 = false := by decide +kernel
def e240 : Key := (0,13,11,1,zz88,[w32, w1, w2, w3, w14, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found240 : entry rl rm0 rg 13 e240 = false := by decide +kernel
def e241 : Key := (0,13,11,1,zz89,[w1, w3, w4, w5, w8, w9, w63])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found241 : entry rl rm0 rg 13 e241 = false := by decide +kernel
def e242 : Key := (1,12,11,1,zz59,[w13, w1, w30, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found242 : entry rl rm0 rg 13 e242 = false := by decide +kernel
def e243 : Key := (0,13,11,1,zz90,[w38, w15, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found243 : entry rl rm0 rg 13 e243 = false := by decide +kernel
def e244 : Key := (0,13,11,1,zz91,[w1, w2, w26, w11, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found244 : entry rl rm0 rg 13 e244 = false := by decide +kernel
def e245 : Key := (1,12,11,1,zz63,[w1, w24, w2, w27, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found245 : entry rl rm0 rg 13 e245 = false := by decide +kernel
def e246 : Key := (0,13,11,1,zz92,[w1, w2, w34, w3, w4, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found246 : entry rl rm0 rg 13 e246 = false := by decide +kernel
def e247 : Key := (0,13,11,1,zz93,[w1, w61, w22, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found247 : entry rl rm0 rg 13 e247 = false := by decide +kernel
def e248 : Key := (0,13,11,1,zz94,[w28, w0, w1, w2, w3, w4, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found248 : entry rl rm0 rg 13 e248 = false := by decide +kernel
def e249 : Key := (0,13,11,1,zz95,[w1, w2, w3, w4, w31, w10, w5, w8, w9])
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma found249 : entry rl rm0 rg 13 e249 = false := by decide +kernel
def page0 : List Key := [e99]
lemma pageOk0 : Items page0 := itemCons found99 (emptyItems)
def page1 : List Key := [e85, e88, e150, e176, e178, e179, e186, e231]
lemma pageOk1 : Items page1 := itemCons found85 (itemCons found88 (itemCons found150 (itemCons found176 (itemCons found178 (itemCons found179 (itemCons found186 (itemCons found231 (emptyItems))))))))
def page2 : List Key := [e12, e27, e56, e123, e168]
lemma pageOk2 : Items page2 := itemCons found12 (itemCons found27 (itemCons found56 (itemCons found123 (itemCons found168 (emptyItems)))))
def page3 : List Key := [e45, e58, e65, e163]
lemma pageOk3 : Items page3 := itemCons found45 (itemCons found58 (itemCons found65 (itemCons found163 (emptyItems))))
def page4 : List Key := [e54, e73, e92, e115, e142, e195]
lemma pageOk4 : Items page4 := itemCons found54 (itemCons found73 (itemCons found92 (itemCons found115 (itemCons found142 (itemCons found195 (emptyItems))))))
def page5 : List Key := [e76, e127]
lemma pageOk5 : Items page5 := itemCons found76 (itemCons found127 (emptyItems))
def page6 : List Key := [e90, e216]
lemma pageOk6 : Items page6 := itemCons found90 (itemCons found216 (emptyItems))
def page7 : List Key := [e79, e80]
lemma pageOk7 : Items page7 := itemCons found79 (itemCons found80 (emptyItems))
def page8 : List Key := [e149, e200, e230, e244]
lemma pageOk8 : Items page8 := itemCons found149 (itemCons found200 (itemCons found230 (itemCons found244 (emptyItems))))
def page9 : List Key := [e3, e82, e202, e215, e222]
lemma pageOk9 : Items page9 := itemCons found3 (itemCons found82 (itemCons found202 (itemCons found215 (itemCons found222 (emptyItems)))))
def page10 : List Key := [e59, e220, e236]
lemma pageOk10 : Items page10 := itemCons found59 (itemCons found220 (itemCons found236 (emptyItems)))
def page11 : List Key := [e31, e39, e48, e108, e135, e219]
lemma pageOk11 : Items page11 := itemCons found31 (itemCons found39 (itemCons found48 (itemCons found108 (itemCons found135 (itemCons found219 (emptyItems))))))
def page12 : List Key := [e22, e70, e106, e189, e240]
lemma pageOk12 : Items page12 := itemCons found22 (itemCons found70 (itemCons found106 (itemCons found189 (itemCons found240 (emptyItems)))))
def page13 : List Key := [e206]
lemma pageOk13 : Items page13 := itemCons found206 (emptyItems)
def page14 : List Key := [e10, e46, e84, e160, e194, e199, e228]
lemma pageOk14 : Items page14 := itemCons found10 (itemCons found46 (itemCons found84 (itemCons found160 (itemCons found194 (itemCons found199 (itemCons found228 (emptyItems)))))))
def page15 : List Key := [e33, e51, e143, e185, e188, e233]
lemma pageOk15 : Items page15 := itemCons found33 (itemCons found51 (itemCons found143 (itemCons found185 (itemCons found188 (itemCons found233 (emptyItems))))))
def page17 : List Key := [e42, e53]
lemma pageOk17 : Items page17 := itemCons found42 (itemCons found53 (emptyItems))
def page18 : List Key := [e50, e86, e116, e134, e212, e249]
lemma pageOk18 : Items page18 := itemCons found50 (itemCons found86 (itemCons found116 (itemCons found134 (itemCons found212 (itemCons found249 (emptyItems))))))
def page19 : List Key := [e6, e63, e114, e139]
lemma pageOk19 : Items page19 := itemCons found6 (itemCons found63 (itemCons found114 (itemCons found139 (emptyItems))))
def page20 : List Key := [e83, e102, e124, e238]
lemma pageOk20 : Items page20 := itemCons found83 (itemCons found102 (itemCons found124 (itemCons found238 (emptyItems))))
def page21 : List Key := [e1, e7, e28, e38, e57, e203]
lemma pageOk21 : Items page21 := itemCons found1 (itemCons found7 (itemCons found28 (itemCons found38 (itemCons found57 (itemCons found203 (emptyItems))))))
def page22 : List Key := [e97, e98, e140, e207]
lemma pageOk22 : Items page22 := itemCons found97 (itemCons found98 (itemCons found140 (itemCons found207 (emptyItems))))
def page23 : List Key := [e26, e41, e62, e87, e146]
lemma pageOk23 : Items page23 := itemCons found26 (itemCons found41 (itemCons found62 (itemCons found87 (itemCons found146 (emptyItems)))))
def page24 : List Key := [e15, e131, e151, e208, e217, e226, e246, e247]
lemma pageOk24 : Items page24 := itemCons found15 (itemCons found131 (itemCons found151 (itemCons found208 (itemCons found217 (itemCons found226 (itemCons found246 (itemCons found247 (emptyItems))))))))
def page25 : List Key := [e9, e19, e74, e147, e174, e177, e221]
lemma pageOk25 : Items page25 := itemCons found9 (itemCons found19 (itemCons found74 (itemCons found147 (itemCons found174 (itemCons found177 (itemCons found221 (emptyItems)))))))
def page26 : List Key := [e126]
lemma pageOk26 : Items page26 := itemCons found126 (emptyItems)
def page27 : List Key := [e0, e66, e101, e235]
lemma pageOk27 : Items page27 := itemCons found0 (itemCons found66 (itemCons found101 (itemCons found235 (emptyItems))))
def page28 : List Key := [e24, e29, e35, e67, e103, e122]
lemma pageOk28 : Items page28 := itemCons found24 (itemCons found29 (itemCons found35 (itemCons found67 (itemCons found103 (itemCons found122 (emptyItems))))))
def page29 : List Key := [e91, e128, e197, e198, e242]
lemma pageOk29 : Items page29 := itemCons found91 (itemCons found128 (itemCons found197 (itemCons found198 (itemCons found242 (emptyItems)))))
def page30 : List Key := [e43, e49, e100, e111, e190, e241]
lemma pageOk30 : Items page30 := itemCons found43 (itemCons found49 (itemCons found100 (itemCons found111 (itemCons found190 (itemCons found241 (emptyItems))))))
def page31 : List Key := [e25, e69, e129, e171, e180]
lemma pageOk31 : Items page31 := itemCons found25 (itemCons found69 (itemCons found129 (itemCons found171 (itemCons found180 (emptyItems)))))
def page32 : List Key := [e71, e132, e133, e137]
lemma pageOk32 : Items page32 := itemCons found71 (itemCons found132 (itemCons found133 (itemCons found137 (emptyItems))))
def page33 : List Key := [e60, e112]
lemma pageOk33 : Items page33 := itemCons found60 (itemCons found112 (emptyItems))
def page34 : List Key := [e187, e191, e204, e211]
lemma pageOk34 : Items page34 := itemCons found187 (itemCons found191 (itemCons found204 (itemCons found211 (emptyItems))))
def page35 : List Key := [e68, e78, e173, e205]
lemma pageOk35 : Items page35 := itemCons found68 (itemCons found78 (itemCons found173 (itemCons found205 (emptyItems))))
def page36 : List Key := [e40, e119]
lemma pageOk36 : Items page36 := itemCons found40 (itemCons found119 (emptyItems))
def page37 : List Key := [e158]
lemma pageOk37 : Items page37 := itemCons found158 (emptyItems)
def page38 : List Key := [e121, e152, e170]
lemma pageOk38 : Items page38 := itemCons found121 (itemCons found152 (itemCons found170 (emptyItems)))
def page39 : List Key := [e34, e37, e107, e155, e175, e225]
lemma pageOk39 : Items page39 := itemCons found34 (itemCons found37 (itemCons found107 (itemCons found155 (itemCons found175 (itemCons found225 (emptyItems))))))
def page40 : List Key := [e8, e113, e172]
lemma pageOk40 : Items page40 := itemCons found8 (itemCons found113 (itemCons found172 (emptyItems)))
def page41 : List Key := [e4, e23, e109, e164]
lemma pageOk41 : Items page41 := itemCons found4 (itemCons found23 (itemCons found109 (itemCons found164 (emptyItems))))
def page42 : List Key := [e52, e81, e120, e157, e182, e210, e248]
lemma pageOk42 : Items page42 := itemCons found52 (itemCons found81 (itemCons found120 (itemCons found157 (itemCons found182 (itemCons found210 (itemCons found248 (emptyItems)))))))
def page43 : List Key := [e5, e11, e89, e136, e192, e227]
lemma pageOk43 : Items page43 := itemCons found5 (itemCons found11 (itemCons found89 (itemCons found136 (itemCons found192 (itemCons found227 (emptyItems))))))
def page44 : List Key := [e13, e138, e156]
lemma pageOk44 : Items page44 := itemCons found13 (itemCons found138 (itemCons found156 (emptyItems)))
def page45 : List Key := [e47, e154, e162]
lemma pageOk45 : Items page45 := itemCons found47 (itemCons found154 (itemCons found162 (emptyItems)))
def page46 : List Key := [e21, e32, e61, e153, e167]
lemma pageOk46 : Items page46 := itemCons found21 (itemCons found32 (itemCons found61 (itemCons found153 (itemCons found167 (emptyItems)))))
def page48 : List Key := [e239]
lemma pageOk48 : Items page48 := itemCons found239 (emptyItems)
def page49 : List Key := [e105, e169]
lemma pageOk49 : Items page49 := itemCons found105 (itemCons found169 (emptyItems))
def page50 : List Key := [e117, e224, e243]
lemma pageOk50 : Items page50 := itemCons found117 (itemCons found224 (itemCons found243 (emptyItems)))
def page51 : List Key := [e144, e183]
lemma pageOk51 : Items page51 := itemCons found144 (itemCons found183 (emptyItems))
def page52 : List Key := [e16, e94]
lemma pageOk52 : Items page52 := itemCons found16 (itemCons found94 (emptyItems))
def page53 : List Key := [e30, e93, e96, e118, e229, e232]
lemma pageOk53 : Items page53 := itemCons found30 (itemCons found93 (itemCons found96 (itemCons found118 (itemCons found229 (itemCons found232 (emptyItems))))))
def page54 : List Key := [e55, e141, e165]
lemma pageOk54 : Items page54 := itemCons found55 (itemCons found141 (itemCons found165 (emptyItems)))
def page55 : List Key := [e72, e161, e201, e214]
lemma pageOk55 : Items page55 := itemCons found72 (itemCons found161 (itemCons found201 (itemCons found214 (emptyItems))))
def page56 : List Key := [e64, e75, e95, e125, e148, e166, e209]
lemma pageOk56 : Items page56 := itemCons found64 (itemCons found75 (itemCons found95 (itemCons found125 (itemCons found148 (itemCons found166 (itemCons found209 (emptyItems)))))))
def page57 : List Key := [e44, e159, e213]
lemma pageOk57 : Items page57 := itemCons found44 (itemCons found159 (itemCons found213 (emptyItems)))
def page58 : List Key := [e77, e130, e145, e184]
lemma pageOk58 : Items page58 := itemCons found77 (itemCons found130 (itemCons found145 (itemCons found184 (emptyItems))))
def page59 : List Key := [e2, e18, e20, e104, e223]
lemma pageOk59 : Items page59 := itemCons found2 (itemCons found18 (itemCons found20 (itemCons found104 (itemCons found223 (emptyItems)))))
def page60 : List Key := [e14, e36, e196]
lemma pageOk60 : Items page60 := itemCons found14 (itemCons found36 (itemCons found196 (emptyItems)))
def page61 : List Key := [e110, e193, e237]
lemma pageOk61 : Items page61 := itemCons found110 (itemCons found193 (itemCons found237 (emptyItems)))
def page62 : List Key := [e218]
lemma pageOk62 : Items page62 := itemCons found218 (emptyItems)
def page63 : List Key := [e17, e181, e234, e245]
lemma pageOk63 : Items page63 := itemCons found17 (itemCons found181 (itemCons found234 (itemCons found245 (emptyItems))))
def pages : List (List Key) := [page0, page1, page2, page3, page4, page5, page6, page7, page8, page9, page10, page11, page12, page13, page14, page15, [], page17, page18, page19, page20, page21, page22, page23, page24, page25, page26, page27, page28, page29, page30, page31, page32, page33, page34, page35, page36, page37, page38, page39, page40, page41, page42, page43, page44, page45, page46, [], page48, page49, page50, page51, page52, page53, page54, page55, page56, page57, page58, page59, page60, page61, page62, page63]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma pagesOk : Pages pages := pageCons pageOk0 (pageCons pageOk1 (pageCons pageOk2 (pageCons pageOk3 (pageCons pageOk4 (pageCons pageOk5 (pageCons pageOk6 (pageCons pageOk7 (pageCons pageOk8 (pageCons pageOk9 (pageCons pageOk10 (pageCons pageOk11 (pageCons pageOk12 (pageCons pageOk13 (pageCons pageOk14 (pageCons pageOk15 (pageCons emptyItems (pageCons pageOk17 (pageCons pageOk18 (pageCons pageOk19 (pageCons pageOk20 (pageCons pageOk21 (pageCons pageOk22 (pageCons pageOk23 (pageCons pageOk24 (pageCons pageOk25 (pageCons pageOk26 (pageCons pageOk27 (pageCons pageOk28 (pageCons pageOk29 (pageCons pageOk30 (pageCons pageOk31 (pageCons pageOk32 (pageCons pageOk33 (pageCons pageOk34 (pageCons pageOk35 (pageCons pageOk36 (pageCons pageOk37 (pageCons pageOk38 (pageCons pageOk39 (pageCons pageOk40 (pageCons pageOk41 (pageCons pageOk42 (pageCons pageOk43 (pageCons pageOk44 (pageCons pageOk45 (pageCons pageOk46 (pageCons emptyItems (pageCons pageOk48 (pageCons pageOk49 (pageCons pageOk50 (pageCons pageOk51 (pageCons pageOk52 (pageCons pageOk53 (pageCons pageOk54 (pageCons pageOk55 (pageCons pageOk56 (pageCons pageOk57 (pageCons pageOk58 (pageCons pageOk59 (pageCons pageOk60 (pageCons pageOk61 (pageCons pageOk62 (pageCons pageOk63 (emptyPages))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def cachedHit : Oracle := fun l m g K key => l == rl && m == rm0 && g == rg && K == 13 && (pages.getD (memoIndex key) []).contains key
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma cachedHit_good : Good cachedHit := by
  intro l m g K key hh
  simp only [cachedHit,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hh
  obtain ⟨⟨⟨⟨hl,hm⟩,hg⟩,hk⟩,mem⟩ := hh
  rw [hl,hm,hg,hk]
  exact pickPage pagesOk (memoIndex key) key mem
end PEqualNP.Outside.L_meta_33286.Grade.BinarySearch.Memo
namespace PEqualNP.Outside.L_meta_33286.Grade
lemma passCons {α : Type} {x : α} {xs : List α} {p : α → Bool} (h : p x = true) (t : xs.all p = true) : (x :: xs).all p = true := by
  simp only [List.all_cons,Bool.and_eq_true]
  exact ⟨h,t⟩
def floorRowRows : List (Nat × Nat × Nat) := [(0,1,0), (0,4,0), (0,0x200,0), (0,0x800,0), (0,0x20000,0), (0,0x80000,0), (0,0x20000000,0), (0,0x100000000,0), (0,0x10000000000,0), (0,0x20000000000,0), (0,0x80000000000,0), (0,0x800000000000,0), (0,0x2000000000000,0), (0,0x10000000000000,0), (0,0x20000000000000,0), (0,0x400000000000000,0), (0,0x1000000000000000,0), (0,0x4000000000000000,0), (0,0x20000000000000000,0), (0,0x100000000000000000,0), (0,0x400000000000000000,0), (0,0x2dabcd74fedff5f5fa,1), (1,1,0), (1,4,0), (1,0x200,0), (1,0x800,0), (1,0x20000,0), (1,0x80000,0), (1,0x20000000,0), (1,0x100000000,0), (1,0x10000000000,0), (1,0x20000000000,0), (1,0x80000000000,0), (1,0x800000000000,0), (1,0x2000000000000,0), (1,0x10000000000000,0), (1,0x20000000000000,0), (1,0x400000000000000,0), (1,0x1000000000000000,0), (1,0x4000000000000000,0), (1,0x20000000000000000,0), (1,0x100000000000000000,0), (1,0x400000000000000000,0), (1,0x2dabcd74fedff5f5fa,1), (2,0x7fffffffffffffffff,1), (3,0x7fffffffffffffffff,1), (4,0x7fffffffffffffffff,1), (5,0x7fffffffffffffffff,1), (6,0x7fffffffffffffffff,1), (7,0x7fffffffffffffffff,1), (8,0x7fffffffffffffffff,1), (9,0x7fffffffffffffffff,1), (10,0x7fffffffffffffffff,1), (11,0x7fffffffffffffffff,1), (12,0x7fffffffffffffffff,1)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow0 : okS PP 4 12 (0,1,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow1 : okS PP 4 12 (0,4,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow2 : okS PP 4 12 (0,0x200,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow3 : okS PP 4 12 (0,0x800,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow4 : okS PP 4 12 (0,0x20000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow5 : okS PP 4 12 (0,0x80000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow6 : okS PP 4 12 (0,0x20000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow7 : okS PP 4 12 (0,0x100000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow8 : okS PP 4 12 (0,0x10000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow9 : okS PP 4 12 (0,0x20000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow10 : okS PP 4 12 (0,0x80000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow11 : okS PP 4 12 (0,0x800000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow12 : okS PP 4 12 (0,0x2000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow13 : okS PP 4 12 (0,0x10000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow14 : okS PP 4 12 (0,0x20000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow15 : okS PP 4 12 (0,0x400000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow16 : okS PP 4 12 (0,0x1000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow17 : okS PP 4 12 (0,0x4000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow18 : okS PP 4 12 (0,0x20000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow19 : okS PP 4 12 (0,0x100000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow20 : okS PP 4 12 (0,0x400000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow21 : okS PP 4 12 (0,0x2dabcd74fedff5f5fa,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow22 : okS PP 4 12 (1,1,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow23 : okS PP 4 12 (1,4,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow24 : okS PP 4 12 (1,0x200,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow25 : okS PP 4 12 (1,0x800,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow26 : okS PP 4 12 (1,0x20000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow27 : okS PP 4 12 (1,0x80000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow28 : okS PP 4 12 (1,0x20000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow29 : okS PP 4 12 (1,0x100000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow30 : okS PP 4 12 (1,0x10000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow31 : okS PP 4 12 (1,0x20000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow32 : okS PP 4 12 (1,0x80000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow33 : okS PP 4 12 (1,0x800000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow34 : okS PP 4 12 (1,0x2000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow35 : okS PP 4 12 (1,0x10000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow36 : okS PP 4 12 (1,0x20000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow37 : okS PP 4 12 (1,0x400000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow38 : okS PP 4 12 (1,0x1000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow39 : okS PP 4 12 (1,0x4000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow40 : okS PP 4 12 (1,0x20000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow41 : okS PP 4 12 (1,0x100000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow42 : okS PP 4 12 (1,0x400000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow43 : okS PP 4 12 (1,0x2dabcd74fedff5f5fa,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow44 : okS PP 4 12 (2,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow45 : okS PP 4 12 (3,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow46 : okS PP 4 12 (4,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow47 : okS PP 4 12 (5,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow48 : okS PP 4 12 (6,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow49 : okS PP 4 12 (7,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow50 : okS PP 4 12 (8,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow51 : okS PP 4 12 (9,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow52 : okS PP 4 12 (10,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow53 : okS PP 4 12 (11,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorRow54 : okS PP 4 12 (12,0x7fffffffffffffffff,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem floorThirteen : Imp [] 4 13 := by
  apply imp_run floorRowRows PPok (by decide +kernel)
  exact passCons floorRow0 (passCons floorRow1 (passCons floorRow2 (passCons floorRow3 (passCons floorRow4 (passCons floorRow5 (passCons floorRow6 (passCons floorRow7 (passCons floorRow8 (passCons floorRow9 (passCons floorRow10 (passCons floorRow11 (passCons floorRow12 (passCons floorRow13 (passCons floorRow14 (passCons floorRow15 (passCons floorRow16 (passCons floorRow17 (passCons floorRow18 (passCons floorRow19 (passCons floorRow20 (passCons floorRow21 (passCons floorRow22 (passCons floorRow23 (passCons floorRow24 (passCons floorRow25 (passCons floorRow26 (passCons floorRow27 (passCons floorRow28 (passCons floorRow29 (passCons floorRow30 (passCons floorRow31 (passCons floorRow32 (passCons floorRow33 (passCons floorRow34 (passCons floorRow35 (passCons floorRow36 (passCons floorRow37 (passCons floorRow38 (passCons floorRow39 (passCons floorRow40 (passCons floorRow41 (passCons floorRow42 (passCons floorRow43 (passCons floorRow44 (passCons floorRow45 (passCons floorRow46 (passCons floorRow47 (passCons floorRow48 (passCons floorRow49 (passCons floorRow50 (passCons floorRow51 (passCons floorRow52 (passCons floorRow53 (passCons floorRow54 (rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
noncomputable def gradeCheck (p : Nat × Nat) : Bool := !BinarySearch.Memo.checkM BinarySearch.Memo.cachedHit [] (pr GG 4) 4 13 1 p.1 p.2
def gradeRowRows : List (Nat × Nat) := [(1,0), (4,0), (0x200,0), (0x800,0), (0x20000,0), (0x80000,0), (0x20000000,0), (0x100000000,0), (0x10000000000,0), (0x20000000000,0), (0x80000000000,0), (0x800000000000,0), (0x2000000000000,0), (0x10000000000000,0), (0x20000000000000,0), (0x400000000000000,0), (0x1000000000000000,0), (0x4000000000000000,0), (0x20000000000000000,0), (0x100000000000000000,0), (0x400000000000000000,0), (0x2dabcd74fedff5f5fa,1)]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow0 : gradeCheck (1,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow1 : gradeCheck (4,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow2 : gradeCheck (0x200,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow3 : gradeCheck (0x800,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow4 : gradeCheck (0x20000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow5 : gradeCheck (0x80000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow6 : gradeCheck (0x20000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow7 : gradeCheck (0x100000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow8 : gradeCheck (0x10000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow9 : gradeCheck (0x20000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow10 : gradeCheck (0x80000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow11 : gradeCheck (0x800000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow12 : gradeCheck (0x2000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow13 : gradeCheck (0x10000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow14 : gradeCheck (0x20000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow15 : gradeCheck (0x400000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow16 : gradeCheck (0x1000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow17 : gradeCheck (0x4000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow18 : gradeCheck (0x20000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow19 : gradeCheck (0x100000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow20 : gradeCheck (0x400000000000000000,0) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem gradeRow21 : gradeCheck (0x2dabcd74fedff5f5fa,1) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem sevenGrade : HasGrade 1 (4,13) := by
  apply gradeFromFloor (t := 1) floorThirteen (by decide +kernel) (by decide +kernel)
  intro S sw hl
  refine BinarySearch.rejectMinimum (Q := pr GG 4) (L := 14) (by decide +kernel) (by decide) (by decide) ?_ sw hl floorThirteen gradeRowRows (by decide +kernel) ?_
  · intro e he
    exact GGok e (List.mem_of_mem_filter he)
  · have all : gradeRowRows.all gradeCheck = true := by
      exact passCons gradeRow0 (passCons gradeRow1 (passCons gradeRow2 (passCons gradeRow3 (passCons gradeRow4 (passCons gradeRow5 (passCons gradeRow6 (passCons gradeRow7 (passCons gradeRow8 (passCons gradeRow9 (passCons gradeRow10 (passCons gradeRow11 (passCons gradeRow12 (passCons gradeRow13 (passCons gradeRow14 (passCons gradeRow15 (passCons gradeRow16 (passCons gradeRow17 (passCons gradeRow18 (passCons gradeRow19 (passCons gradeRow20 (passCons gradeRow21 (rfl))))))))))))))))))))))
    intro p hp
    simpa only [gradeCheck,BinarySearch.Memo.checkM_eq BinarySearch.Memo.cachedHit_good,Bool.not_eq_true'] using List.all_eq_true.mp all p hp
end PEqualNP.Outside.L_meta_33286.Grade
namespace PEqualNP.Outside.L_meta_33286

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 8 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b


def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 8) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 8) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 8) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 8) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

def stock : Set F := Set.range fun (i : Fin 8) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

def pt (n : ℕ) : X := fun i => n.testBit i

theorem good_at {i c f} (a b d : ℕ)
    (h : (f (Function.update (pt a) i true) != f (pt a)) &&
        (rs i c f (pt b) != rs i c f (pt d)) = true) : ¬ Smp i c f := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨ha, hb⟩ := h
  rintro (hi | ⟨v, e⟩)
  · exact ha (hi _ _)
  · rw [e] at hb
    simp at hb

def rd (w : List F) (i : ℕ) : F := fun x => (w.map fun f => f x).getD i false

def gv (w : List F) (g : Gate) : F := fun x => g.op.eval (g.inputs.map fun i => rd w i x)

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

theorem fold_eval (gs : List Gate) (x : X) : ∀ w : List F,
    (gs.foldl (fun w g => w ++ [gv w g]) w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons, ih, List.map_append, List.map_cons, List.map_nil]
    rfl

def target : F := fun x => (x 0 && x 3) || (x 1 && x 4) || (x 0 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def witness : List Gate := [
  ⟨.or, [4,7]⟩,
  ⟨.or, [0,7]⟩,
  ⟨.or, [1,6]⟩,
  ⟨.or, [0,2]⟩,
  ⟨.or, [5,6]⟩,
  ⟨.or, [3,9]⟩,
  ⟨.and, [10,8]⟩,
  ⟨.and, [12,13]⟩,
  ⟨.and, [3,9]⟩,
  ⟨.and, [1,6]⟩,
  ⟨.and, [11,7]⟩,
  ⟨.or, [14,15]⟩,
  ⟨.or, [19,16]⟩,
  ⟨.or, [20,17]⟩,
  ⟨.or, [21,18]⟩
]

theorem witness_ok : ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp [witness] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_eval : ∀ x : X, Circuit.eval ⟨witness, 22⟩ (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem target_eq : ∀ x : X, target x = decide (∃ i < ([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  decide +kernel

end PEqualNP.Outside.L_meta_33286


namespace PEqualNP.Outside.L_meta_33286.Counted
open PEqualNP.CircuitLowerBounds

def val (s : Set F) (f : F) := Cst f ∨ f ∈ s

inductive Flow (f : F) : Set F → Nat → Nat → Prop
  | done {s} : val s f → Flow f s 0 0
  | neg {s a q u} : val s a → Flow f (insert (fun x => !a x) s) q u → Flow f s q (u+1)
  | two {s t a b q u} : val s a → val s b → Flow f (insert (comb t a b) s) q u → Flow f s (q+1) u

theorem constSimplify (s : Set F) {a b : F} (t : Bool) (ha : val s a) (hb : val s b)
    (h : Cst a ∨ Cst b) : val s (comb t a b) := by
  rcases h with ⟨e,rfl⟩|⟨e,rfl⟩
  · by_cases eq : e=t
    · subst t
      rw [show comb e (fun _ => e) b = b by funext x; cases e <;> simp [comb]]
      exact hb
    · exact Or.inl ⟨e,by funext x; cases e <;> cases t <;> simp_all [comb]⟩
  · by_cases eq : e=t
    · subst t
      rw [show comb e a (fun _ => e) = a by funext x; cases e <;> simp [comb]]
      exact ha
    · exact Or.inl ⟨e,by funext x; cases e <;> cases t <;> simp_all [comb]⟩

theorem restricted {i c} {s : Set F} {f k u} (p : Flow f s k u) :
    ∀ t : Set F, (∀ a ∈ s, val t (rs i c a)) →
    ∃ j ≤ k, Flow (rs i c f) t j u ∧ (j = k → (∀ a ∈ s, Smp i c a) → Smp i c f) := by
  have xfer {s t : Set F} (hs : ∀ a ∈ s, val t (rs i c a)) {a} (h : val s a) : val t (rs i c a) := by
    rcases h with ⟨b,rfl⟩ | h
    · exact Or.inl ⟨b,rfl⟩
    · exact hs a h
  have simply {s : Set F} (hs : ∀ a ∈ s, Smp i c a) {a} (h : val s a) : Smp i c a := by
    rcases h with ⟨b,rfl⟩ | h
    · exact Or.inl fun _ _ => rfl
    · exact hs a h
  have nest {s : Set F} {a} (b) (h : val s a) : val (insert b s) a :=
    h.elim Or.inl (fun v => Or.inr (Set.mem_insert_of_mem _ v))
  induction p with
  | done h => exact fun t hs => ⟨0,le_rfl,.done (xfer hs h),fun _ sm => simply sm h⟩
  | @neg s a k u ha tail ih =>
    intro t hs
    let g : F := fun x => !rs i c a x
    obtain ⟨j,hj,p,act⟩ := ih (insert g t) (by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · exact Or.inr (Set.mem_insert _ _)
      · exact nest _ (hs z hz))
    refine ⟨j,hj,.neg (xfer hs ha) p,fun eq sm => act eq ?_⟩
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rcases simply sm ha with ind | ⟨b,eq⟩
      · exact Or.inl fun x b => congrArg not (ind x b)
      · exact Or.inr ⟨!b,by funext x; exact congrArg not (congrFun eq x)⟩
    · exact sm _ hz
  | @two s tag a b k u ha hb tail ih =>
    intro t hs
    have pa := xfer hs ha
    have pb := xfer hs hb
    by_cases hc : Cst (rs i c a) ∨ Cst (rs i c b)
    · obtain ⟨j,hj,p,_⟩ := ih t (by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|hz
        · exact constSimplify t tag pa pb hc
        · exact hs z hz)
      exact ⟨j,by omega,p,fun eq => by omega⟩
    · obtain ⟨j,hj,p,act⟩ := ih (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl|hz
        · exact Or.inr (Set.mem_insert _ _)
        · exact nest _ (hs z hz))
      refine ⟨j+1,by omega,.two pa pb p,fun eq sm => act (by omega) ?_⟩
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|hz
      · have ia := (simply sm ha).resolve_right (fun h => hc (.inl h))
        have ib := (simply sm hb).resolve_right (fun h => hc (.inr h))
        exact Or.inl fun x v => by simp [comb,ia x v,ib x v]
      · exact sm z hz

theorem save {k u} (full : Flow target stock k u) :
    ∃ j < k, Flow (rs 2 false target) stock j u := by
  have hstock : ∀ a ∈ stock, val stock (rs 2 false a) := by
    rintro _ ⟨i,rfl⟩
    by_cases hi : i = 2
    · subst i
      exact Or.inl ⟨false,by funext x; simp [rs]⟩
    · exact Or.inr ⟨i,by funext x; simp [rs,Function.update_of_ne hi]⟩
  have ns : ¬Smp 2 false target := good_at 128 0 9 (by decide +kernel)
  obtain ⟨j,hj,p,act⟩ := restricted full stock hstock
  exact ⟨j,lt_of_le_of_ne hj (fun e => ns (act e (fun a ha => li_smp (stock_li 2 a ha)))),p⟩

end PEqualNP.Outside.L_meta_33286.Counted

namespace PEqualNP.Outside.L_meta_33286.Counted
open PEqualNP.CircuitLowerBounds

theorem rd_val {s : Set F} {w : List F} (hw : ∀ u ∈ w, val s u) (i : ℕ) : val s (rd w i) := by
  by_cases h : i < w.length
  · rw [show rd w i = w[i] by funext x; simp [rd,h]]
    exact hw _ (List.getElem_mem h)
  · exact Or.inl ⟨false,by funext x; simp [rd,Nat.le_of_not_lt h]⟩

theorem dispatch {s : Set F} {w : List F} (hw : ∀ u ∈ w, val s u) (g : Gate)
    (hop : g.op = .and ∨ g.op = .or ∨ g.op = .not) (hl : g.inputs.length ≤ 2) :
    val s (gv w g) ∨
    (isNot g = true ∧ ∃ a, val s a ∧ gv w g = fun x => !a x) ∨
    (isNot g = false ∧ ∃ t a b, val s a ∧ val s b ∧ gv w g = comb t a b) := by
  obtain ⟨op,args⟩ := g
  simp only at hop hl
  rcases args with _ | ⟨i,_ | ⟨j,_ | ⟨k,r⟩⟩⟩
  · exact Or.inl (Or.inl ⟨op.eval [],by funext x; simp [gv]⟩)
  · rcases hop with rfl | rfl | rfl
    · apply Or.inl
      rw [show gv w ⟨.and,[i]⟩ = rd w i by funext x; simp [gv,GateOp.eval]]
      exact rd_val hw i
    · apply Or.inl
      rw [show gv w ⟨.or,[i]⟩ = rd w i by funext x; simp [gv,GateOp.eval]]
      exact rd_val hw i
    · exact Or.inr (Or.inl ⟨rfl,_,rd_val hw i,by funext x; simp [gv,GateOp.eval]⟩)
  · rcases hop with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨rfl,true,_,_,rd_val hw i,rd_val hw j,by funext x; simp [gv,GateOp.eval,comb]⟩)
    · exact Or.inr (Or.inr ⟨rfl,false,_,_,rd_val hw i,rd_val hw j,by funext x; simp [gv,GateOp.eval,comb]⟩)
    · exact Or.inr (Or.inl ⟨rfl,_,rd_val hw i,by funext x; simp [gv,GateOp.eval]⟩)
  · simp at hl

theorem flowOf (gs : List Gate)
    (good : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (o : ℕ) :
    ∀ w : List F, ∀ s : Set F, (∀ a ∈ w, val s a) →
    ∃ q ≤ (gs.filter fun g => !isNot g).length, ∃ u ≤ (gs.filter isNot).length,
      Flow (rd (gs.foldl (fun w g => w ++ [gv w g]) w) o) s q u := by
  induction gs with
  | nil => exact fun w s hw => ⟨0,le_rfl,0,le_rfl,.done (rd_val hw _)⟩
  | cons g gs ih =>
    intro w s hw
    have hg := good g (by simp)
    have next := ih (fun a ha => good a (by simp [ha])) (w ++ [gv w g])
    have supply (b : F) (eq : gv w g = b) : ∀ a ∈ w ++ [gv w g], val (insert b s) a := by
      intro a h
      rcases List.mem_append.mp h with ha|ha
      · exact (hw a ha).elim Or.inl (fun v => Or.inr (Set.mem_insert_of_mem _ v))
      · rw [List.mem_singleton.mp ha,eq]
        exact Or.inr (Set.mem_insert _ _)
    rcases dispatch hw g hg.1 hg.2 with h | ⟨sg,a,ha,eq⟩ | ⟨sg,t,a,b,ha,hb,eq⟩
    · obtain ⟨q,hq,u,hu,p⟩ := next s (by
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact hw a ha
        · exact List.mem_singleton.mp ha ▸ h)
      refine ⟨q,?_,u,?_,p⟩ <;> cases eq : isNot g <;> simp [eq] <;> omega
    · obtain ⟨q,hq,u,hu,p⟩ := next _ (supply _ eq)
      exact ⟨q,by simpa [sg] using hq,u+1,by simpa [sg] using hu,.neg ha p⟩
    · obtain ⟨q,hq,u,hu,p⟩ := next _ (supply _ eq)
      exact ⟨q+1,by simpa [sg] using hq,u,by simpa [sg] using hu,.two ha hb p⟩

theorem liftCircuit (gs : List Gate) (o : Nat)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (ev : ∀ x : X, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    ∃ q < (gs.filter fun g => !isNot g).length, ∃ u ≤ (gs.filter isNot).length,
        Flow (rs 2 false target) stock q u := by
  let w := List.ofFn fun (i : Fin 8) (x : X) => x i
  obtain ⟨k,hk,u,hu,p⟩ := flowOf gs hg o w stock (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact Or.inr ⟨i,rfl⟩)
  have eq : rd (gs.foldl (fun w g => w ++ [gv w g]) w) o = target := by
    funext x
    change ((gs.foldl _ w).map _).getD _ _ = _
    rw [fold_eval]
    simpa [w,List.map_ofFn,Function.comp_def,Circuit.eval,Circuit.wires] using ev x
  rw [eq] at p
  obtain ⟨j,hj,pr⟩ := save p
  exact ⟨j,by omega,u,hu,pr⟩

end PEqualNP.Outside.L_meta_33286.Counted

namespace PEqualNP.Outside.L_meta_33286.Counted
open PEqualNP.CircuitLowerBounds
abbrev M := Grade.mz 4
abbrev T := Grade.tz 4
def perm : Fin 8 → Fin 8 := ![4,6,2,5,3,1,0,7]
def sourceRow (k : Nat) : X := fun i => (Grade.rawP.getD i.val 0).testBit k
def bitsRow (k : Nat) : X := fun i => sourceRow k (perm i)
def Rep (w : Nat) (f : F) := ∀ k, w.testBit k = (M.testBit k && f (bitsRow k))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem repTarget : Rep T (rs 2 false target) := by
  intro k
  have form : Grade.EF &&& M = T := by decide +kernel
  have isOff : Grade.rawP.getD 2 0 &&& M = 0 := by decide +kernel
  rw [←form,Nat.testBit_and]
  cases hm : M.testBit k with
  | false => simp
  | true =>
    simp only [Bool.and_true,Bool.true_and]
    have un := congrArg (fun w : Nat => w.testBit k) isOff
    simp only [Nat.testBit_and,hm,Bool.and_true,Nat.zero_testBit] at un
    have raw : sourceRow k 2 = false := un
    have mapF : ∀ x : X, x 2 = false → Grade.f x = rs 2 false target (fun i => x (perm i)) := by decide +kernel
    exact (Grade.f_bit k).trans (mapF (sourceRow k) raw)

theorem repr {s : Set F} {S : Set Nat} {f : F} (h : val s f) (h0 : 0 ∈ S) (hm : M ∈ S)
    (supply : ∀ a ∈ s, ∃ w ∈ S, Rep w a) : ∃ w ∈ S, Rep w f := by
  rcases h with ⟨b,rfl⟩|h
  · cases b
    · exact ⟨0,h0,fun k => by simp⟩
    · exact ⟨M,hm,fun k => by simp⟩
  · exact supply f h

theorem realize {s : Set F} {f : F} {b n} (h : Flow f s b n) (rf : Rep T f)
    (S : Set Nat) (h0 : 0 ∈ S) (hm : M ∈ S)
    (supply : ∀ a ∈ s, ∃ w ∈ S, Rep w a) : Grade.Steps M T (b+n) n S := by
  induction h generalizing S with
  | done h =>
    obtain ⟨w,hw,r⟩ := repr h h0 hm supply
    have e : w = T := Nat.eq_of_testBit_eq (fun k => (r k).trans (rf k).symm)
    exact .done (e ▸ hw)
  | @neg s a b n ha tail ih =>
    obtain ⟨w,hw,r⟩ := repr ha h0 hm supply
    apply Grade.Steps.un hw
    apply ih (insert (w ^^^ M) S) (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ hm)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact ⟨_,Set.mem_insert _ _,fun k => by rw [Nat.testBit_xor,r k]; dsimp only; cases M.testBit k <;> cases a (bitsRow k) <;> rfl⟩
    · obtain ⟨a,ha,r⟩ := supply z hz
      exact ⟨a,Set.mem_insert_of_mem _ ha,r⟩
  | @two s t a b q n ha hb tail ih =>
    obtain ⟨u,hu,ru⟩ := repr ha h0 hm supply
    obtain ⟨v,hv,rv⟩ := repr hb h0 hm supply
    rw [show q+1+n=(q+n)+1 by omega]
    apply Grade.Steps.bi (d := !t) hu hv
    apply ih (insert (Grade.op (!t) u v) S) (Set.mem_insert_of_mem _ h0) (Set.mem_insert_of_mem _ hm)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · refine ⟨_,Set.mem_insert _ _,?_⟩
      intro k
      cases t <;> simp only [Grade.op,Bool.not_true,Bool.not_false,Bool.cond_true,Bool.cond_false,
        Nat.testBit_and,Nat.testBit_or,ru k,rv k,comb,Bool.false_eq_true,if_false,if_true]
      all_goals cases M.testBit k <;> cases a (bitsRow k) <;> cases b (bitsRow k) <;> rfl
    · obtain ⟨a,ha,r⟩ := supply z hz
      exact ⟨a,Set.mem_insert_of_mem _ ha,r⟩

theorem sevenBinary (lo : Grade.HasGrade 1 (4,13)) {q u}
    (p : Flow (rs 2 false target) stock q u) (hu : u ≤ 1) : 13 ≤ q := by
  let S := Grade.C M (Grade.WZ [] 4)
  have ss : Grade.Steps M T (q+u) u S := by
    apply realize p repTarget S (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    rintro _ ⟨i,rfl⟩
    let w := Grade.rawP.getD (perm i).val 0
    have hw : w ∈ Grade.rawP := by
      have hi : (perm i).val < Grade.rawP.length := by rw [Grade.rawP_len]; exact (perm i).isLt
      simpa only [w,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using List.getElem_mem hi
    refine ⟨w &&& M,Or.inl ⟨w,by simpa [Grade.rawL] using hw,rfl⟩,?_⟩
    intro k
    simp only [Nat.testBit_and,Bool.and_comm,w,bitsRow,sourceRow]
  by_contra! h
  exact lo (q+u) u hu (by change q+u < 13+u; omega) ss

end PEqualNP.Outside.L_meta_33286.Counted
namespace PEqualNP.Outside.L_meta_33286.Counted
open PEqualNP.CircuitLowerBounds
theorem filterOne (gs : List Gate) (unique : ∀ i j : Fin gs.length,
    (gs.get i).op = .not → (gs.get j).op = .not → i = j) : (gs.filter isNot).length ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have sub := ih (fun i j hi hj => by
      have h := unique i.succ j.succ hi hj
      exact Fin.succ_inj.mp h)
    by_cases ng : isNot g = true
    · have hno : ∀ z ∈ gs, isNot z = false := by
        intro z hz
        obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hz
        by_contra! yes
        have eqop {x : Gate} (h : isNot x = true) : x.op = .not := by
          unfold isNot at h
          cases z : x.op <;> simp_all
        have yy : isNot gs[k] = true := by cases h : isNot gs[k] <;> simp_all
        have same : (⟨0,by simp⟩ : Fin (g::gs).length) = ⟨k+1,by simp; omega⟩ := unique ⟨0,by simp⟩ ⟨k+1,by simp; omega⟩ (eqop ng) (eqop yy)
        simp at same
      have empty : gs.filter isNot = [] := List.filter_eq_nil_iff.mpr (fun z hz => by simp [hno z hz])
      simp [ng,empty]
    · simpa [ng] using sub

theorem monoFromGrade (lo : Grade.HasGrade 1 (4,13)) :
∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gs o hg unique ev
  have computes : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x :=
    fun x => (ev x).trans (target_eq x).symm
  by_cases small : gs.length ≤ 14
  · obtain ⟨q,hq,u,hu,p⟩ := liftCircuit gs o hg computes
    have bound := sevenBinary lo p (hu.trans (filterOne gs unique))
    have hlen := List.length_filter_le (fun g => !isNot g) gs
    have hall : ∀ g ∈ gs, (!isNot g) = true := by
      rw [← List.length_filter_eq_length_iff]
      omega
    refine ⟨gs,o,?_,le_rfl,ev⟩
    intro g hm
    refine ⟨?_,(hg _ hm).2⟩
    rcases (hg _ hm).1 with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have c := hall g hm
      simp [isNot,h] at c
  · exact ⟨witness,22,witness_ok,by change 15 ≤ gs.length; omega,fun x => (witness_eval x).trans (target_eq x)⟩
end PEqualNP.Outside.L_meta_33286.Counted
theorem PEqualNP.Outside.L_meta_33286 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 0, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) :=
  PEqualNP.Outside.L_meta_33286.Counted.monoFromGrade PEqualNP.Outside.L_meta_33286.Grade.sevenGrade

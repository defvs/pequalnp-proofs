import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61181_aux
abbrev Word (k : ℕ) := Fin k → Bool
abbrev Height (n : ℕ) := Fin n → Fin 3
abbrev Merge (n : ℕ) := Fin n → Fin 3 → Fin 3 → Fin 3 → Fin 3
def laws {n} (op : Merge n) := ∀ v a b, op v a a b=a ∧ op v a b a=a ∧ op v b a a=a
def combine {n} (op : Merge n) (x y z : Height n) := fun v => op v (x v) (y v) (z v)
def stable {n} (op : Merge n) (ok : Height n → Prop) := ∀ x y z, ok x → ok y → ok z → ok (combine op x y z)
def matchAt {n k} (port : Fin k → Fin n) (g : Word k) (h : Height n) (i : Fin k) := (h (port i)).val=(g i).toNat
def covers {n k} (ok : Height n → Prop) (port : Fin k → Fin n) := ∀ g : Word k, ∃ h, ok h ∧ ∀ i,matchAt port g h i
lemma matchMerge {n k} (op : Merge n) (law : laws op) (port : Fin k → Fin n) (g : Word k) (h x y : Height n) (i : Fin k)
    (eq : (matchAt port g h i ∧ matchAt port g x i) ∨ (matchAt port g h i ∧ matchAt port g y i) ∨
      (matchAt port g x i ∧ matchAt port g y i)) : matchAt port g (combine op h x y) i := by
  rcases eq with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · have e : x (port i)=h (port i) := Fin.ext (q.trans p.symm)
    simpa only [matchAt,combine,e,(law ..).1] using p
  · have e : y (port i)=h (port i) := Fin.ext (q.trans p.symm)
    simpa only [matchAt,combine,e,(law ..).2.1] using p
  · have e : y (port i)=x (port i) := Fin.ext (q.trans p.symm)
    simpa only [matchAt,combine,e,(law ..).2.2] using p
lemma fullProjection {n k} (op : Merge n) (law : laws op) (ok : Height n → Prop) (st : stable op ok)
    (port : Fin k → Fin n) (nonempty : ∃ x,ok x)
    (one : ∀ i (a : Bool),∃ x,ok x ∧ (x (port i)).val=a.toNat)
    (two : ∀ i j,i≠j → ∀ a b : Bool, ∃ x,ok x ∧ (x (port i)).val=a.toNat ∧ (x (port j)).val=b.toNat) :
    covers ok port := by
  classical
  intro g
  have extend (S : Finset (Fin k)) : ∃ h,ok h ∧ ∀ i∈S, matchAt port g h i := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases big : 2 < S.card
      · obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp big
        have seek (i) (hi : i∈S) := ih (S.erase i) (Finset.erase_ssubset hi)
        obtain ⟨x,hx,px⟩ := seek a ha
        obtain ⟨y,hy,py⟩ := seek b hb
        obtain ⟨z,hz,pz⟩ := seek c hc
        refine ⟨_,st x y z hx hy hz,?_⟩
        intro i hi
        apply matchMerge op law
        by_cases e : i=a
        · subst i
          exact Or.inr (Or.inr ⟨py _ (Finset.mem_erase.mpr ⟨ab,hi⟩),pz _ (Finset.mem_erase.mpr ⟨ac,hi⟩)⟩)
        · by_cases f : i=b
          · subst i
            exact Or.inr (Or.inl ⟨px _ (Finset.mem_erase.mpr ⟨e,hi⟩),pz _ (Finset.mem_erase.mpr ⟨bc,hi⟩)⟩)
          · exact Or.inl ⟨px _ (Finset.mem_erase.mpr ⟨e,hi⟩),py _ (Finset.mem_erase.mpr ⟨f,hi⟩)⟩
      · by_cases emp : S.card=0
        · obtain ⟨h,hh⟩ := nonempty
          exact ⟨h,hh,by simp [Finset.card_eq_zero.mp emp]⟩
        by_cases sg : S.card=1
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp sg
          obtain ⟨h,hh,matchi⟩ := one i (g i)
          exact ⟨h,hh,by simpa [matchAt] using matchi⟩
        · obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp (show S.card=2 by omega)
          obtain ⟨h,hh,pi,pj⟩ := two i j ij (g i) (g j)
          exact ⟨h,hh,by simpa [matchAt,pi,pj]⟩
  obtain ⟨h,hh,all⟩ := extend Finset.univ
  exact ⟨h,hh,fun i => all i (Finset.mem_univ i)⟩
lemma conservative {n} (op : Merge n) (law : laws op) (v : Fin n) (a b c : Fin 3) :
    op v a b c=a ∨ op v a b c=b ∨ op v a b c=c := by
  by_cases ab : a=b
  · subst b; exact Or.inl (law ..).1
  by_cases ac : a=c
  · subst c; exact Or.inl (law ..).2.1
  by_cases bc : b=c
  · subst c; exact Or.inr (Or.inl (law ..).2.2)
  generalize op v a b c=t
  omega
def restricted {n} (ok : Height n → Prop) (S : Finset (Fin n × Fin 3)) (h : Height n) := ok h ∧ ∀ v,(v,h v)∈S
lemma restrictedStable {n} (op : Merge n) (law : laws op) (ok : Height n → Prop) (st : stable op ok)
    (S : Finset (Fin n × Fin 3)) : stable op (restricted ok S) := by
  rintro x y z ⟨hx,px⟩ ⟨hy,py⟩ ⟨hz,pz⟩
  refine ⟨st x y z hx hy hz,fun v => ?_⟩
  rcases conservative op law v (x v) (y v) (z v) with e|e|e <;> simp only [combine,e]
  exacts [px v,py v,pz v]
lemma minimalDomains {n k} (ok : Height n → Prop) (port : Fin k → Fin n) (all : covers ok port) :
    ∃ S : Finset (Fin n × Fin 3), covers (restricted ok S) port ∧
      ∀ v a,(v,a)∈S → ∃ g : Word k, ∀ h, restricted ok S h → (∀ i,matchAt port g h i) → h v=a := by
  classical
  let F := (Finset.univ : Finset (Finset (Fin n × Fin 3))).filter (fun S => covers (restricted ok S) port)
  have univ : Finset.univ∈F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro g
    obtain ⟨x,hx,mat⟩ := all g
    exact ⟨x,⟨hx,fun _ => Finset.mem_univ _⟩,mat⟩
  obtain ⟨S,hs,small⟩ := F.exists_min_image Finset.card ⟨_,univ⟩
  refine ⟨S,(Finset.mem_filter.mp hs).2,?_⟩
  intro v a ha
  by_contra! none
  have smaller : S.erase (v,a)∈F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro g
    obtain ⟨h,⟨yes,dom⟩,mat,ne⟩ := none g
    refine ⟨h,⟨yes,fun u => Finset.mem_erase.mpr ⟨?_,dom u⟩⟩,mat⟩
    rintro eq
    have e := congrArg Prod.fst eq
    change u=v at e
    subst u
    exact ne (congrArg Prod.snd eq)
  exact (Nat.not_lt_of_ge (small _ smaller)) (Finset.card_lt_card (Finset.erase_ssubset ha))
end PEqualNP.Outside.L_meta_61181_aux

namespace PEqualNP.Outside.L_meta_61181_aux
abbrev Cube := Bool × Bool × Bool
def e0 : Cube := (true,false,false)
def e1 : Cube := (false,true,false)
def e2 : Cube := (false,false,true)
def majority (a b c : Bool) := (a && b) || (a && c) || (b && c)
def med (u v w : Cube) : Cube := (majority u.1 v.1 w.1,majority u.2.1 v.2.1 w.2.1,majority u.2.2 v.2.2 w.2.2)
def col (a b c : Bool) (w : Cube) := match a,b,c with
  | false,false,false => false
  | true,true,true => true
  | true,false,false => w.1
  | false,true,false => w.2.1
  | false,false,true => w.2.2
  | false,true,true => !w.1
  | true,false,true => !w.2.1
  | true,true,false => !w.2.2
def between (w u v : Cube) := (w.1=u.1 ∨ w.1=v.1) ∧ (w.2.1=u.2.1 ∨ w.2.1=v.2.1) ∧ (w.2.2=u.2.2 ∨ w.2.2=v.2.2)
lemma colCorner : ∀ a b c, col a b c e0=a ∧ col a b c e1=b ∧ col a b c e2=c := by decide
lemma colMed : ∀ a b c u v w,col a b c (med u v w)=majority (col a b c u) (col a b c v) (col a b c w) := by decide +kernel
lemma colMix : ∀ a b c w u v, between w u v → col a b c w=col a b c u ∨ col a b c w=col a b c v := by
  unfold between
  decide +kernel
lemma majorPair : ∀ a b c, (a=majority a b c ∧ b=majority a b c) ∨ (a=majority a b c ∧ c=majority a b c) ∨
    (b=majority a b c ∧ c=majority a b c) := by decide
def permits (f p w : Cube) := (f.1=true ∨ w.1=p.1) ∧ (f.2.1=true ∨ w.2.1=p.2.1) ∧ (f.2.2=true ∨ w.2.2=p.2.2)
lemma thirdBool : ∀ x y z : Bool, x≠z → y≠z → x=y := by decide
lemma describeCube (F : Cube → Prop) (p : Cube) (hp : F p)
    (mix : ∀ u v w,F u → F v → between w u v → F w) : ∃ f : Cube, ∀ w,F w ↔ permits f p w := by
  classical
  let free (coord : Cube → Bool) := decide (∃ z, F z ∧ coord z≠coord p)
  have coordinate (c : Cube → Bool) (b : Bool) :
      (∃ z,F z ∧ c z=b) ↔ free c=true ∨ b=c p := by
    constructor
    · rintro ⟨z,ok,rfl⟩
      by_cases eq : c z=c p
      · exact Or.inr eq
      · exact Or.inl (decide_eq_true ⟨z,ok,eq⟩)
    · rintro (hf|rfl)
      · by_cases eq : b=c p
        · exact ⟨p,hp,eq.symm⟩
        · obtain ⟨z,hz,diff⟩ := of_decide_eq_true hf
          exact ⟨z,hz,thirdBool _ _ _ diff eq⟩
      · exact ⟨p,hp,rfl⟩
  refine ⟨(free Prod.fst,free (fun z => z.2.1),free (fun z => z.2.2)),?_⟩
  intro w
  unfold permits
  simp only [←coordinate]
  constructor
  · intro h
    exact ⟨⟨w,h,rfl⟩,⟨w,h,rfl⟩,⟨w,h,rfl⟩⟩
  · rintro ⟨⟨a,ha,ax⟩,⟨b,hb,by'⟩,⟨c,hc,cz⟩⟩
    let ab : Cube := (a.1,b.2.1,b.2.2)
    have hab : F ab := mix a b ab ha hb ⟨Or.inl rfl,Or.inr rfl,Or.inr rfl⟩
    exact mix ab c w hab hc ⟨Or.inl ax.symm,Or.inl by'.symm,Or.inr cz.symm⟩
def allShapes (a b c : Cube) := ∀ w, permits a e0 w ∨ permits b e1 w ∨ permits c e2 w
def privateShapes (a b c : Cube) := ¬permits a e0 e1 ∧ ¬permits a e0 e2 ∧ ¬permits b e1 e0 ∧
  ¬permits b e1 e2 ∧ ¬permits c e2 e0 ∧ ¬permits c e2 e1
def chosenShape (t : Fin 3) (a b c w : Cube) := if t=0 then permits a e0 w else if t=1 then permits b e1 w else permits c e2 w
instance (a b c : Cube) : Decidable (permits a b c) := by unfold permits;infer_instance
instance (a b c : Cube) : Decidable (allShapes a b c) := by unfold allShapes;infer_instance
instance (a b c : Cube) : Decidable (privateShapes a b c) := by unfold privateShapes;infer_instance
instance (t : Fin 3) (a b c w : Cube) : Decidable (chosenShape t a b c w) := by
  unfold chosenShape
  split
  · infer_instance
  · split <;> infer_instance
def tripleOK (a b c : Cube) (t : Fin 3) := ∀ u v w, permits a e0 u → permits b e1 v → permits c e2 w → chosenShape t a b c (med u v w)
instance (a b c : Cube) (t : Fin 3) : Decidable (tripleOK a b c t) := by unfold tripleOK;infer_instance
def against (a b c : Cube) := privateShapes a b c → allShapes a b c → ∀ t : Fin 3, ¬tripleOK a b c t
instance (a b c : Cube) : Decidable (against a b c) := by unfold against;infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma threeImpossible : ∀ a b c : Cube, privateShapes a b c → allShapes a b c → ∀ t : Fin 3,
    ¬∀ u v w, permits a e0 u → permits b e1 v → permits c e2 w → chosenShape t a b c (med u v w) := by
  change ∀ a b c : Cube, against a b c
  decide +kernel
end PEqualNP.Outside.L_meta_61181_aux

namespace PEqualNP.Outside.L_meta_61181_aux
def AtPin {n k} (R : Height n → Prop) (port : Fin k → Fin n) (v : Fin n) (a : Fin 3) (g : Word k) :=
  ∃ h,R h ∧ (∀ i,matchAt port g h i) ∧ h v=a
def rectangular {k} (F : Word k → Prop) := ∀ u v w,F u → F v → (∀ i,w i=u i ∨ w i=v i) → F w
lemma rectPin {n k} (op : Merge n) (law : laws op) (R : Height n → Prop) (st : stable op R)
    (p : Fin k → Fin n) (all : covers R p) (v : Fin n) (a : Fin 3) : rectangular (AtPin R p v a) := by
  rintro x y g ⟨h,hh,hx,ha⟩ ⟨j,hj,jy,ja⟩ mix
  obtain ⟨q,hq,qg⟩ := all g
  refine ⟨_,st _ _ _ hh hj hq,fun i => ?_,?_⟩
  · apply matchMerge op law
    rcases mix i with e|e
    · exact Or.inr (Or.inl ⟨by simpa only [matchAt,e] using hx i,qg i⟩)
    · exact Or.inr (Or.inr ⟨by simpa only [matchAt,e] using jy i,qg i⟩)
  · simp only [combine,ha,ja,(law ..).1]
lemma separator {k} (F : Word k → Prop) (rect : rectangular F) (w : Word k) (hw : ¬F w) (non : ∃ y,F y) :
    ∃ i,∀ y,F y → y i≠w i := by
  classical
  by_contra! none
  have reach (S : Finset (Fin k)) : ∃ y,F y ∧ ∀ i∈S, y i=w i := by
    induction S using Finset.induction_on with
    | empty => obtain ⟨y,fy⟩ := non;exact ⟨y,fy,by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨z,hz,eq⟩ := none i
      obtain ⟨y,hy,rest⟩ := ih
      let u := Function.update y i (z i)
      refine ⟨u,rect y z u hy hz (fun j => ?_),?_⟩
      · by_cases h : j=i <;> simp [u,h]
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|old
        · simpa [u] using eq
        · have h : j≠i := fun e => fresh (e ▸ old)
          simpa [u,h] using rest j old
  obtain ⟨y,hy,eq⟩ := reach Finset.univ
  exact hw ((funext (fun i => eq i (Finset.mem_univ i))) ▸ hy)
lemma twoBoxes {k} (F G : Word k → Prop) (fr : rectangular F) (gr : rectangular G)
    (cover : ∀ g,F g ∨ G g) (pf : ∃ x,F x ∧ ¬G x) (pg : ∃ y,G y ∧ ¬F y) :
    ∃ (i : Fin k) (b : Bool), (∀ g,F g ↔ g i=b) ∧ ∀ g,G g ↔ g i≠b := by
  obtain ⟨x,fx,gx⟩ := pf
  obtain ⟨y,_,fy⟩ := pg
  obtain ⟨i,ex⟩ := separator F fr y fy ⟨x,fx⟩
  have all (w : Word k) (eq : w i=y i) : G w := (cover w).resolve_left (fun fw => ex w fw eq)
  have away (w : Word k) (gw : G w) : w i=y i := by
    by_contra ne
    let z := Function.update x i (y i)
    have gz : G z := all z (by simp [z])
    apply gx (gr z w x gz gw ?_)
    intro j
    by_cases eq : j=i
    · subst j
      exact Or.inr (by have both := ex x fx; cases h : x i <;> cases h' : w i <;> cases h'' : y i <;> simp_all)
    · exact Or.inl (by simp [z,eq])
  refine ⟨i,!(y i),fun w => ?_,fun w => ?_⟩
  · constructor
    · intro fw
      have ne := ex w fw
      cases h : w i <;> cases h' : y i <;> simp_all
    · intro eq
      exact (cover w).resolve_right (fun gw => by have same := away w gw; cases h : y i <;> simp_all)
  · constructor
    · intro gw;rw [away w gw];cases y i <;> decide
    · intro ne
      apply all
      cases h : w i <;> cases h' : y i <;> simp_all
end PEqualNP.Outside.L_meta_61181_aux

namespace PEqualNP.Outside.L_meta_61181_aux
lemma medAt {n k} (op : Merge n) (law : laws op) (R : Height n → Prop) (st : stable op R)
    (p : Fin k → Fin n) (v : Fin n) (a b c : Fin 3) (x y z : Word k)
    (hx : AtPin R p v a x) (hy : AtPin R p v b y) (hz : AtPin R p v c z) :
    AtPin R p v (op v a b c) (fun i => majority (x i) (y i) (z i)) := by
  obtain ⟨h,hh,px,ha⟩ := hx
  obtain ⟨j,hj,py,jb⟩ := hy
  obtain ⟨s,hs,pz,sc⟩ := hz
  refine ⟨_,st _ _ _ hh hj hs,fun i => ?_,by simp only [combine,ha,jb,sc]⟩
  apply matchMerge op law
  have cx := px i
  have cy := py i
  have cz := pz i
  simp only [matchAt] at cx cy cz ⊢
  rcases majorPair (x i) (y i) (z i) with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact Or.inl ⟨cx.trans (congrArg Bool.toNat e),cy.trans (congrArg Bool.toNat f)⟩
  · exact Or.inr (Or.inl ⟨cx.trans (congrArg Bool.toNat e),cz.trans (congrArg Bool.toNat f)⟩)
  · exact Or.inr (Or.inr ⟨cy.trans (congrArg Bool.toNat e),cz.trans (congrArg Bool.toNat f)⟩)
lemma cannotSeparateThree {k} (F : Fin 3 → Word k → Prop) (rect : ∀ a, rectangular (F a))
    (onto : ∀ w,∃ a,F a w) (t : Fin 3)
    (closed : ∀ u v w,F 0 u → F 1 v → F 2 w → F t (fun i => majority (u i) (v i) (w i)))
    (privateAt : ∀ a,∃ w, ∀ b,F b w → b=a) : False := by
  classical
  choose p hp using privateAt
  let lift (w : Cube) (i : Fin k) := col (p 0 i) (p 1 i) (p 2 i) w
  have c0 : lift e0=p 0 := funext fun i => (colCorner ..).1
  have c1 : lift e1=p 1 := funext fun i => (colCorner ..).2.1
  have c2 : lift e2=p 2 := funext fun i => (colCorner ..).2.2
  have keep (a) : F a (p a) := by
    obtain ⟨b,hb⟩ := onto (p a)
    exact (hp a b hb) ▸ hb
  have mix (a : Fin 3) (u v w : Cube) (fu : F a (lift u)) (fv : F a (lift v)) (ok : between w u v) :
      F a (lift w) := rect a _ _ _ fu fv (fun i => colMix _ _ _ _ _ _ ok)
  obtain ⟨a,ha⟩ := describeCube (fun w => F 0 (lift w)) e0 (c0 ▸ keep 0) (mix 0)
  obtain ⟨b,hb⟩ := describeCube (fun w => F 1 (lift w)) e1 (c1 ▸ keep 1) (mix 1)
  obtain ⟨c,hc⟩ := describeCube (fun w => F 2 (lift w)) e2 (c2 ▸ keep 2) (mix 2)
  have priv : privateShapes a b c := by
    unfold privateShapes
    rw [←ha,←ha,←hb,←hb,←hc,←hc,c0,c1,c2]
    exact ⟨fun h => by have e := hp 1 0 h;omega,fun h => by have e := hp 2 0 h;omega,
      fun h => by have e := hp 0 1 h;omega,fun h => by have e := hp 2 1 h;omega,
      fun h => by have e := hp 0 2 h;omega,fun h => by have e := hp 1 2 h;omega⟩
  have all : allShapes a b c := by
    intro w
    obtain ⟨j,hj⟩ := onto (lift w)
    fin_cases j
    exacts [Or.inl ((ha _).mp hj),Or.inr (Or.inl ((hb _).mp hj)),Or.inr (Or.inr ((hc _).mp hj))]
  apply threeImpossible a b c priv all t
  intro u v w hu hv hw
  have eq : (fun i => majority (lift u i) (lift v i) (lift w i)) = lift (med u v w) := funext fun _ => (colMed ..).symm
  have fact := eq ▸ closed _ _ _ ((ha _).mpr hu) ((hb _).mpr hv) ((hc _).mpr hw)
  fin_cases t
  exacts [(ha _).mp fact,(hb _).mp fact,(hc _).mp fact]
end PEqualNP.Outside.L_meta_61181_aux

namespace PEqualNP.Outside.L_meta_61181_aux
lemma choiceDomains {n k} (R : Height n → Prop) (port : Fin k → Fin n) (op : Merge n) (law : laws op)
    (st : stable op R) (onto : covers R port) (v : Fin n) (D : Finset (Fin 3))
    (within : ∀ h,R h → h v∈D) (priv : ∀ a∈D,∃ g,∀ h,R h → (∀ i,matchAt port g h i) → h v=a) :
    (∃ a,D={a} ∧ ∀ g h, R h → (∀ i,matchAt port g h i) → h v=a) ∨
    ∃ i a b,a≠b ∧ D={a,b} ∧ ∀ g h, R h → (∀ j,matchAt port g h j) → h v=if g i then b else a := by
  classical
  let F := AtPin R port v
  have all (g) : ∃ a,F a g := by
    obtain ⟨h,hr,hg⟩ := onto g
    exact ⟨_,h,hr,hg,rfl⟩
  have privateAt (a) (mem : a∈D) : ∃ g,∀ b,F b g → b=a := by
    obtain ⟨g,single⟩ := priv a mem
    refine ⟨g,?_⟩
    rintro b ⟨h,hr,mat,eq⟩
    exact eq.symm.trans (single h hr mat)
  have small : D.card ≤ 2 := by
    by_contra! large
    have eq : D=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using (show 3 ≤ D.card by omega))
    exact cannotSeparateThree F (rectPin op law R st port onto v) all (op v 0 1 2)
      (medAt op law R st port v 0 1 2) (fun a => privateAt a (by simp [eq]))
  have non : D.Nonempty := by
    obtain ⟨h,hr,_⟩ := onto (fun _ => false)
    exact ⟨_,within h hr⟩
  by_cases one : D.card=1
  · obtain ⟨a,eq⟩ := Finset.card_eq_one.mp one
    refine Or.inl ⟨a,eq,fun g h hh _ => ?_⟩
    simpa [eq] using within h hh
  have pos := Finset.card_pos.mpr non
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp (show D.card=2 by omega)
  have pr (u t : Fin 3) (inD : u∈D) (ne : t≠u) : ∃ g,F u g ∧ ¬F t g := by
    obtain ⟨g,privateG⟩ := privateAt u inD
    obtain ⟨c,hc⟩ := all g
    exact ⟨g,(privateG c hc) ▸ hc,fun bad => ne (privateG t bad)⟩
  have union (g) : F a g ∨ F b g := by
    obtain ⟨h,hr,mat⟩ := onto g
    have mem := within h hr
    simp only [eq,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with ha|hb
    · exact Or.inl ⟨h,hr,mat,ha⟩
    · exact Or.inr ⟨h,hr,mat,hb⟩
  obtain ⟨i,z,fa,fb⟩ := twoBoxes (F a) (F b) (rectPin op law R st port onto v a)
    (rectPin op law R st port onto v b) union (pr a b (by simp [eq]) ab.symm) (pr b a (by simp [eq]) ab)
  have det (g h) (rh : R h) (mh : ∀ j,matchAt port g h j) : h v=if g i=z then a else b := by
    have mem := within h rh
    simp only [eq,Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with e|e
    · simpa [(fa g).mp ⟨h,rh,mh,e⟩] using e
    · simpa [(fb g).mp ⟨h,rh,mh,e⟩] using e
  cases z
  · refine Or.inr ⟨i,a,b,ab,eq,fun g h rh mh => ?_⟩
    cases e : g i <;> simpa [e] using det g h rh mh
  · refine Or.inr ⟨i,b,a,ab.symm,by rw [eq,Finset.pair_comm],fun g h rh mh => ?_⟩
    exact det g h rh mh
end PEqualNP.Outside.L_meta_61181_aux

open PEqualNP.Outside.L_meta_61181_aux

theorem PEqualNP.Outside.L_meta_61181 : (∀ n k : Nat, let P := Fin n
  let I := Fin k
  let H := P → Fin 3
  let Word := I → Bool
  ∀ (ok : H → Prop) (port : I → P) (op : P → Fin 3 → Fin 3 → Fin 3 → Fin 3),
    (∀ v a b, op v a a b = a ∧ op v a b a = a ∧ op v b a a = a) →
    (∀ x y z, ok x → ok y → ok z → ok (fun v => op v (x v) (y v) (z v))) →
    (∃ x, ok x) →
    (∀ x, ok x → ∀ i, (x (port i)).val < 2) →
    (∀ i (a : Bool), ∃ x, ok x ∧ (x (port i)).val = a.toNat) →
    (∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ x, ok x ∧ (x (port i)).val = a.toNat ∧ (x (port j)).val = b.toNat) →
    ∃ (D : P → Finset (Fin 3)) (pick : Word → H),
      (∀ v, (∃ a, D v = {a} ∧ ∀ g, pick g v = a) ∨
        ∃ i a b, a ≠ b ∧ D v = {a,b} ∧ ∀ g, pick g v = (if g i then b else a)) ∧
      ∀ g h, (ok h ∧ (∀ v, h v ∈ D v) ∧ (∀ i, (h (port i)).val = (g i).toNat)) ↔ h = pick g) := by
  intro n k
  dsimp only
  intro ok port op law st non _ one two
  classical
  obtain ⟨S,all,privateAt⟩ := minimalDomains ok port (fullProjection op law ok st port non one two)
  let R := restricted ok S
  let D (v : Fin n) := (Finset.univ : Finset (Fin 3)).filter (fun a => (v,a)∈S)
  have dom (v : Fin n) (a : Fin 3) : a∈D v ↔ (v,a)∈S := by simp [D]
  have choices := all
  choose pick valid portValues using choices
  have form (v : Fin n) := choiceDomains R port op law (restrictedStable op law ok st S) all v (D v)
    (fun h rh => (dom v _).mpr (rh.2 v)) (fun a ha => privateAt v a ((dom v a).mp ha))
  refine ⟨D,pick,?_,?_⟩
  · intro v
    rcases form v with ⟨a,eq,fn⟩|⟨i,a,b,diff,eq,fn⟩
    · exact Or.inl ⟨a,eq,fun g => fn g _ (valid g) (portValues g)⟩
    · exact Or.inr ⟨i,a,b,diff,eq,fun g => fn g _ (valid g) (portValues g)⟩
  · intro g h
    constructor
    · rintro ⟨hh,dh,bits⟩
      have rh : R h := ⟨hh,fun v => (dom v _).mp (dh v)⟩
      funext v
      rcases form v with ⟨_,_,fn⟩|⟨_,_,_,_,_,fn⟩ <;>
        exact (fn g h rh bits).trans (fn g (pick g) (valid g) (portValues g)).symm
    · rintro rfl
      exact ⟨(valid g).1,fun v => (dom v _).mpr ((valid g).2 v),portValues g⟩

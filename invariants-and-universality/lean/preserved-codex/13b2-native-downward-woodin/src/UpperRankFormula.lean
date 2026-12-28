import UpperRankLevelSmall
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj}

private theorem class_rename (C : M.obj → Prop) (p : Formula)
    (pi : Nat → Nat) (s : Nat → M.obj) :
    sharpClassSat M.mem C s (sharpRename pi p) ↔ sharpClassSat M.mem C (s ∘ pi) p := by
  induction p generalizing pi s with
  | eq _ _ | mem _ _ | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _ _) (hq _ _)
  | all a ih =>
    have move (x : M.obj) :
        push x s ∘ push 0 (fun i => pi i + 1) = push x (s ∘ pi) := by
      funext j
      cases j <;> rfl
    constructor
    · intro H x hx
      have k := (ih _ _).mp (H x hx)
      rwa [move x] at k
    · intro H x hx
      apply (ih _ _).mpr
      rw [move x]
      exact H x hx

/-- Full first-order Replacement for the actual rank domain in the original
model, without any extra bound on the defining formula or its range. -/
theorem rank_replacement (h : Inaccessible M κ) (v : levels M κ H)
    (p : Formula) (s : Nat → UpperDomain M (M.app H κ))
    (a : UpperDomain M (M.app H κ))
    (functional : ∀ x, UpperDomain.rel x a →
      ∃ y, p.holds UpperDomain.rel (push y (push x s)) ∧
        ∀ z, p.holds UpperDomain.rel (push z (push x s)) → z = y) :
    ∃ b : UpperDomain M (M.app H κ), ∀ y : UpperDomain M (M.app H κ),
      UpperDomain.rel y b ↔ ∃ x : UpperDomain M (M.app H κ),
        UpperDomain.rel x a ∧ p.holds UpperDomain.rel (push y (push x s)) := by
  let D := M.app H κ
  let pi : Nat → Nat := push 1 (push 0 (fun i => i+3))
  let r := sharpRelativize (.mem 0 1) 2 (sharpRename pi p)
  let s' : Nat → M.obj := push D (fun i => (s i).val)
  let T : (Nat → M.obj) → Prop := fun t => r.holds M.mem t
  have relD : M.D (fun t => T (push (t 0) (push (t 1) (fun i => t (i+5))))) := by
    let si := push 0 (push 1 (fun i => i+5))
    refine ⟨sharpRename si r,fun t => (sharp_rename M.mem r si t).trans ?_⟩
    have e : t ∘ si = push (t 0) (push (t 1) (fun i => t (i+5))) := by
      funext i
      cases i with
      | zero => rfl
      | succ j => cases j <;> rfl
    rw [e]
  have same (x y : UpperDomain M D) :
      T (push x.val (push y.val s')) ↔
        p.holds UpperDomain.rel (push y (push x s)) := by
    let t := push x.val (push y.val s')
    have e : t ∘ pi = (fun i => (push y (push x s) i).val) := by
      funext i
      cases i with
      | zero => rfl
      | succ j => cases j <;> rfl
    change r.holds M.mem t ↔ _
    have q := sharp_relativize M.mem (.mem 0 1) (sharpRename pi p) 2 t
    have defD : (fun z => Formula.holds M.mem (push z (fun _ => t 2)) (.mem 0 1)) =
        (fun z => M.mem z D) := rfl
    rw [defD] at q
    refine q.trans ((class_rename (fun z => M.mem z D) p pi t).trans ?_)
    rw [e]
    exact (UpperDomain.holds_subtype p (push y (push x s))).symm
  obtain ⟨f,rf⟩ := M.relate a.val D s' T relD
  have tr : M.isTrans D := v.trans h.1.1 (at_top _ _)
  obtain ⟨mf,_⟩ := rf.map (fun x hx => by
    let x' : UpperDomain M D := ⟨x,tr _ a.property _ hx⟩
    obtain ⟨y,hy,uniq⟩ := functional x' hx
    refine ⟨y.val,y.property,(same x' y).mpr hy,?_⟩
    intro z hz property
    exact congrArg Subtype.val (uniq ⟨z,hz⟩ ((same x' ⟨z,hz⟩).mp property)))
  obtain ⟨b,bd,img⟩ := rank_image_closed h v a.property mf
  refine ⟨⟨b,bd⟩,fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x,hx,hit⟩ := (img y.val).mp hy
    let x' : UpperDomain M D := ⟨x,tr _ a.property _ hx⟩
    exact ⟨x',hx,(same x' y).mp ((rf.2 _ _ hx y.property).mp hit)⟩
  · rintro ⟨x,hx,p⟩
    exact (img y.val).mpr ⟨x.val,hx,(rf.2 _ _ hx y.property).mpr ((same x y).mpr p)⟩

/-- A model-coded map between members of the actual rank domain is itself
a member. The bound is a fixed two-step successor of one common lower level. -/
theorem rank_map_mem (h : Inaccessible M κ) (v : levels M κ H)
    {A B f : M.obj} (ha : M.mem A (M.app H κ)) (hb : M.mem B (M.app H κ))
    (mf : M.Map f A B) : M.mem f (M.app H κ) := by
  obtain ⟨i,hi,sa⟩ := (v.2 _ (at_top _ _) _).mp ha
  obtain ⟨j,hj,sb⟩ := (v.2 _ (at_top _ _) _).mp hb
  have common : ∃ n, M.mem n κ ∧ M.sub A (M.app H n) ∧ M.sub B (M.app H n) := by
    rcases h.1.1.2.2 _ _ hi hj with eq|lt|lt
    · exact ⟨i,hi,sa,eq.symm ▸ sb⟩
    · exact ⟨j,hj,fun x hx => v.mono h.1.1 (below_top hj) lt _ (sa _ hx),sb⟩
    · exact ⟨i,hi,sa,fun x hx => v.mono h.1.1 (below_top hi) lt _ (sb _ hx)⟩
  obtain ⟨n,hn,sa,sb⟩ := common
  have n1 := inaccessible_succ_mem h hn
  have n2 := inaccessible_succ_mem h n1
  have pair_at {i x y : M.obj} (hi : M.mem (M.succ i) κ)
      (hx : M.mem x (M.app H i)) (hy : M.mem y (M.app H i)) :
      M.mem (M.pair x y) (M.app H (M.succ i)) := by
    refine (v.2 _ (below_top hi) _).mpr ⟨i,at_top _ _,?_⟩
    intro z hz
    rcases (M.laws.pair_spec _ _ _).mp hz with eq|eq
    · exact eq.symm ▸ hx
    · exact eq.symm ▸ hy
  refine (v.2 _ (at_top _ _) _).mpr ⟨M.succ (M.succ n),n2,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mf.1 _ ht
  have p := sa _ hx
  have q := sb _ (mf.2 _ hx).1
  exact pair_at n2 (pair_at n1 p p) (pair_at n1 p q)

/-- Choice in the actual rank domain: both the ambient ordinal indexing
one internal member and its very same well-ordering bijection lie there. -/
theorem rank_choice_witness (h : Inaccessible M κ) (v : levels M κ H)
    {A : M.obj} (ha : M.mem A (M.app H κ)) :
    ∃ b f, M.mem b (M.app H κ) ∧ M.mem f (M.app H κ) ∧ M.Ordinal b ∧
      M.Map f A b ∧ M.InjOn f A ∧ M.Onto f A b := by
  obtain ⟨b,bo,f,mf,inj,onto⟩ := M.laws.choice A
  obtain ⟨g,mg,ginj,_,_⟩ := inverse mf inj onto
  obtain ⟨q,qκ,aq⟩ := rank_member_small h v ha
  have bκ : M.mem b κ := by
    rcases ord_compare bo h.1.1 with sub|below
    · exact (smaller h.1 qκ (ZFCModel.trans (sub_bound sub)
        (ZFCModel.trans ⟨g,mg,ginj⟩ aq))).elim
    · exact below
  have br := v.ordinals h.1.1 (at_top _ _) _ bκ
  exact ⟨b,f,br,rank_map_mem h v ha br mf,bo,mf,inj,onto⟩

end IU13B2.Dyadic.InternalTree.Loom


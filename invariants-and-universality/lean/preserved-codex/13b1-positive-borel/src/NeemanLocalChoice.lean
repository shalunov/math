import NeemanStocks

/-! Local witnesses in a rank carrier. A test can look at the carrier's
own membership structure and use a parameter, including a coded tuple.
The bound on the witnesses, not a replacement schema, is essential. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P j n W t θ H A B D R p : M.obj}

abbrev Test (M : ZFCModel.{0}) := M.obj → M.obj → M.obj → M.obj → Prop

def AdmittedTest (M : ZFCModel.{0}) (w : Test M) :=
  Adm M (fun Z s => w Z (s 2) (s 4) (s 5))

def LocalChoice (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ w : Test M, AdmittedTest M w →
  ∀ d, M.mem d X → ∀ a, M.mem a X → ∀ p, M.mem p X →
  (∀ i, M.mem i d → ∃ y, M.mem y a ∧ w X p i y) →
  ∃ f, M.mem f X ∧ M.Map f d a ∧ ∀ i, M.mem i d → w X p i (M.app f i)

theorem test_relation {w : Test M} (hw : AdmittedTest M w) (tx : M.isTrans X)
    (d : M.mem D X) (a : M.mem A X) (q : M.mem p X) :
    ∃ R, M.Rel D A R (w X p) := by
  obtain ⟨k,g⟩ := hw
  let l := k+6
  let b := num M l
  have m₂ : M.mem (num M 2) b := num_lt M (show 2 < k+6 by omega)
  have m₄ : M.mem (num M 4) b := num_lt M (show 4 < k+6 by omega)
  have m₅ : M.mem (num M 5) b := num_lt M (show 5 < k+6 by omega)
  obtain ⟨U,u⟩ := M.map_space b X
  obtain ⟨S,_,h,_,_⟩ := g l (by unfold l; omega) X X U U u u
  obtain ⟨R,r⟩ := M.relate D A
    (push S (push p (push (num M 2) (push (num M 4) (M.env (num M 5))))))
    (fun v => ∃ s, M.mem s (v 2) ∧ M.atPair s (v 4) (v 3) ∧
      M.atPair s (v 5) (v 0) ∧ M.atPair s (v 6) (v 1)) (by sets16410)
  change M.Rel D A R (fun i y => ∃ s, M.mem s S ∧ M.atPair s (num M 2) p ∧
      M.atPair s (num M 4) i ∧ M.atPair s (num M 5) y) at r
  refine ⟨R,r.1,fun i y di ay => (r.2 _ _ di ay).trans ?_⟩
  have read s (hs : M.mem s U) : M.mem s S ↔
      w X (M.app s (num M 2)) (M.app s (num M 4)) (M.app s (num M 5)) :=
    h.2 _ hs (fun r => M.app s (num M r)) (fun _ _ => rfl)
  constructor
  · rintro ⟨s,hs,e,f,g'⟩
    have m := (u _).mp (h.1 _ hs)
    have t := (read _ (h.1 _ hs)).mp hs
    rwa [map_at m e,map_at m f,map_at m g'] at t
  intro hit
  obtain ⟨s,ms,es⟩ := constant b q
  obtain ⟨v,mv,ev,iv⟩ := change_at (a := num M 4) ms (tx _ d _ di)
  obtain ⟨t,mt,et,yt⟩ := change_at (a := num M 5) mv (tx _ a _ ay)
  have e₂ : M.app t (num M 2) = p := by
    rw [←et _ m₂ (num_ne M (by decide)),←ev _ m₂ (num_ne M (by decide)),es _ m₂]
  have e₄ := (et _ m₄ (num_ne M (by decide))).symm.trans (iv m₄)
  have e₅ := yt m₅
  exact ⟨t,(read _ ((u _).mpr mt)).mpr (by rwa [e₂,e₄,e₅]),
    e₂ ▸ (mt.2 _ m₂).2,e₄ ▸ (mt.2 _ m₄).2,e₅ ▸ (mt.2 _ m₅).2⟩

theorem rank_choice (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) : LocalChoice M (M.app H θ) := by
  intro w hw D d A a p q hit
  obtain ⟨R,r⟩ := test_relation hw (h.trans o (at_top _ _)) d a q
  obtain ⟨f,m,v⟩ := select r hit
  obtain ⟨U,u⟩ := M.map_space D A
  exact ⟨f,h.trans o (at_top _ _) _ (Lift.rank_tuples o lim h d a u) _ ((u _).mpr m),m,v⟩

private def ChoiceIn (M : ZFCModel.{0}) (X : M.obj) (w : Test M) :=
  ∀ d, M.mem d X → ∀ a, M.mem a X → ∀ p, M.mem p X →
  (∀ i, M.mem i X → M.mem i d → ∃ y, M.mem y X ∧ M.mem y a ∧ w X p i y) →
  ∃ f, M.mem f X ∧ MapInRank M X d a f ∧
    ∀ i, M.mem i X → M.mem i d → ∀ y, M.mem y X → graphIn M X f i y → w X p i y

private theorem choice_test {w : Test M} (hw : AdmittedTest M w) :
    Adm M (fun Z _ => ChoiceIn M Z w) := by
  have a := ((member M 4 0).imp (((member M 5 1).and hw).some 5)).all 4
  have b := ((member M 4 0).imp (((graphIn_adm M 3 4 5 (by decide) (by decide)
    (by decide)).imp hw).all 5)).all 4
  exact (((a.imp (((mapInRank_adm M).and b).some 3)).all 2 |>.all 1).all 0)

private theorem local_iff (tx : M.isTrans X) :
    LocalChoice M X ↔ ∀ w : Test M, AdmittedTest M w → ChoiceIn M X w := by
  constructor
  · intro l w hw d dx a ax p px hit
    obtain ⟨f,fx,m,c⟩ := l w hw d dx a ax p px (by
      intro i di
      obtain ⟨y,_,a',v⟩ := hit i (tx _ dx _ di) di
      exact ⟨y,a',v⟩)
    refine ⟨f,fx,(mapInRank_iff tx dx ax fx).mpr m,fun i ix di y yx g => ?_⟩
    rw [← map_at m ((graphIn_iff tx fx ix yx).mp g)]
    exact c _ di
  intro l w hw d dx a ax p px hit
  obtain ⟨f,fx,r,c⟩ := l w hw d dx a ax p px (by
    intro i _ di
    obtain ⟨y,ay,v⟩ := hit i di
    exact ⟨y,tx _ ax _ ay,ay,v⟩)
  have m := (mapInRank_iff tx dx ax fx).mp r
  refine ⟨f,fx,m,fun i di => ?_⟩
  have ix := tx _ dx _ di
  have yx := tx _ ax _ (m.2 i di).1
  exact c i ix di _ yx ((graphIn_iff tx fx ix yx).mpr (m.2 i di).2)

theorem choice_transfer (e : Elementary M X P j) (tx : M.isTrans X)
    (tp : M.isTrans P) (d : M.mem t X) : LocalChoice M X ↔ LocalChoice M P := by
  rw [local_iff tx,local_iff tp]
  exact forall_congr' fun _ => imp_congr_right fun hw => e.transfer3 (choice_test hw) d d d

end IU13B1.Neeman

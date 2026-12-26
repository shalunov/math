import PrefixesJoin224
open IU16410 IU823FO IU222FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {M : Model.{u}} {I J a b r i H L G T U f : M.obj}

variable {F K : M.obj}

theorem part (s : M.sub L J) (b r : M.obj) :
    IU224.restrict M L (draw M J b r) = draw M L b r := by
  apply array_eq (f:=read M (draw M J b r)) (array_spec (by fo)) (drawn _ _ _ _)
  exact fun j hj => array_read (drawn _ _ _ _) (s _ hj)

theorem step (m : FairFacts M) (c : CountableIn M I) (h : Head M I F)
    (hi : M.mem i F) (K b : M.obj) :
    Typical M F (fun r => Extend M I K b F i (draw M F b r)) := by
  let E := erase M F i
  have sub : M.sub E F := fun _ u => ((erase_spec _ _ _ _).mp u).1
  have q : Complement M F E (single M i) := by
    intro x; rw [single_mem,erase_spec]
    exact ⟨fun e => ⟨e ▸ hi,fun z => z.2 e⟩,
      fun ⟨u,v⟩ => byContradiction fun n => v ⟨u,n⟩⟩
  have ci := countable_sub c h.1
  apply (section_iff m.sections ci sub q
    (P:=fun r => Extend M I K b F i (draw M F b r))
    (by unfold Extend erase single Good IU224.restrict X IU222FO.row; pr224)).mpr
  apply typical_all
  intro r _
  obtain ⟨C,count,list⟩ := representatives (head_erase h i).2 b r
  let P := fun w t => Good M I K E w →
    ∃ y, Good M I K F (splice M F E w y) ∧ degree (X M b y i) = degree (X M b t i)
  have v : D (base M).up (fun t => P t.1 t.2) := by
    unfold P Good X IU222FO.row; pr224
  have one (w) (_ : M.mem w C) : Typical M (single M i) (P w) := by
    by_cases u : Good M I K E w
    · exact (sat m c h hi b u).imp (fun _ _ z _ => z)
    exact typical_all (fun _ _ e => (u e).elim)
  apply (m.simultaneous (countable_sub ci (J:=single M i) (fun x hx => (q x).mp hx |>.1))
    count P v one).imp
  intro t _ a w hw e g
  change draw M E b w = IU224.restrict M E (draw M F b (splice M F E r t)) at e
  rw [part sub,keep_draw sub] at e
  have k : ¬ M.mem i E := fun z => ((erase_spec _ _ _ _).mp z).2 rfl
  rw [array_read (drawn _ _ _ _) hi]
  have z : X M b (splice M F E r t) i = X M b t i := by
    rw [X,splice_at hi,ite_eq_right k]; rfl
  rw [z]; exact a w (list w hw e) g

theorem tests (m : FairFacts M) (c : CountableIn M J) (act : IU224.Action M J H)
    (hb : Rows M J b) (p : IU224.Preserves M J H b) (sub : M.sub I J) (K : M.obj) :
    Typical M J (fun r => ∀ F, Head M I F → ∀ i, M.mem i F →
      ∀ y, M.mem y (IU224.sample M J H b r) →
        Extend M I K b F i (IU224.restrict M F y)) := by
  let P := fun F i r => ∀ y, M.mem y (IU224.sample M J H b r) →
    Extend M I K b F i (IU224.restrict M F y)
  have v {Γ : Type u} {A : Ctx M Γ} {x z u : Γ → M.obj} (dx : V A x) (dz : V A z)
      (du : V A u) : D A (fun t => P (x t) (z t) (u t)) := by
    unfold P IU224.sample Extend erase single Good IU224.restrict X IU222FO.row IU224.graph
    repeat' first | with_reducible apply IU224.orbitV | with_reducible apply IU224.drawV | with_reducible apply V.pick | with_reducible apply d_diff | fc1
    all_goals place224
  have ci := countable_sub c sub
  apply (m.simultaneous c (heads_countable ci)
    (fun F r => ∀ i, M.mem i F → P F i r)
    (by apply D.all; apply D.imp; exact (V.last _).mem (V.root M).up.up; apply v <;> fo) ?_).imp
  · exact fun _ _ u F h => u F ((head_spec _ _ _).mpr h)
  intro F hF
  have h := (head_spec _ _ _).mp hF
  apply m.simultaneous c (countable_sub ci h.1) (P F) (by apply v <;> fo)
  intro i hi
  obtain ⟨A,d⟩ := sep (IU224.space M F (IU224.degrees M)) (p:=Extend M I K b F i)
    (by unfold Extend Good IU224.restrict X IU222FO.row; pr224)
  have s : Head M J F := ⟨fun x hx => sub _ (h.1 x hx),h.2⟩
  have a := IU224.rest_maps s.1 (raw.mp hb)
  have full : Typical M F (fun r => M.mem (IU224.draw M F (IU224.restrict M F b) r) A) := by
    apply (step m ci h hi K b).imp
    intro r hr u
    refine (d _).mpr ⟨(IU224.maps_iff _ _ _).mpr (IU224.draw_maps _ _ a (raw.mp hr)),?_⟩
    rw [sameDraw (raw.mpr a) hr]
    have e : draw M F (IU224.restrict M F b) r = draw M F b r := by
      apply array_eq (drawn _ _ _ _) (drawn _ _ _ _)
      intro j hj
      unfold X IU222FO.row IU224.restrict
      rw [IU224.lookup ((V.const b).rd (V.root _)) hj]
    rwa [e]
  exact (placements m c act hb p s full).imp (fun _ _ z y hy => ((d _).mp (z y hy)).2)

end Joined224

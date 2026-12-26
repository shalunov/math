import CollapsedSizes1794

/-! Internal reindexing across a bijection in either direction. The graph
is obtained by separation on the product, using a named intermediate
value. No external enumeration is required. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def link (rev : Bool) (x y : Name B) := if rev then pair y x else pair x y

def along (c : PairClosed M B) (rev : Bool) (f x y : World G) :=
  if rev then Edge c f y x else Edge c f x y

def joinValue (rev : Bool) (f g z : Name B) : B :=
  ⨆ x, ⨆ y, ⨆ v, beq z (pair x v) ⊓ (mem (link rev x y) f ⊓ mem (pair y v) g)

def joined (rev : Bool) (p f g : Name B) := cut p (joinValue rev f g)

theorem joined_truth (rev : Bool) (p f g z : Name B) :
    Truth (mem z (joined rev p f g)) (fun M G => In G z p ∧
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧ ∃ v : Name B, Own M v ∧
        Same G z (pair x v) ∧ In G (link rev x y) f ∧ In G (pair y v) g) := by
  have h (a b : Name B) : beq a b ⊓ joinValue rev f g a ≤ joinValue rev f g b := by
    unfold joinValue
    rw [inf_iSup_eq]
    refine iSup_le fun x => le_iSup_of_le x ?_
    rw [inf_iSup_eq]
    refine iSup_le fun y => le_iSup_of_le y ?_
    rw [inf_iSup_eq]
    refine iSup_le fun v => le_iSup_of_le v ?_
    exact le_inf ((le_inf (inf_le_left.trans_eq (beq_symm _ _))
      (inf_le_right.trans inf_le_left)).trans (beq_trans _ _ _)) (inf_le_right.trans inf_le_right)
  rw [joined,mem_cut _ _ h]
  exact (Truth.atom _).and (Truth.some fun _ => Truth.some fun _ => Truth.some fun _ =>
    (Truth.atom _).and ((Truth.atom _).and (Truth.atom _)))

def Joins (G : Generic M B) (c : PairClosed M B) :=
  ∀ rev : Bool, ∀ p f g : World G, ∃ t : World G,
    ∀ z, Belongs z t ↔ Belongs z p ∧ ∃ x y v, z = ordered c x v ∧ along c rev f x y ∧ Edge c g y v

theorem joins : ∀ᶠ M in club, ∀ G : Generic M B, ∀ c : PairClosed M B, Joins G c := by
  have h (rev : Bool) := diagonal fun p : Name B => diagonal fun f : Name B =>
    diagonal fun g : Name B => (own (joined rev p f g)).and (diagonal fun z => joined_truth rev p f g z)
  filter_upwards [h false,h true] with M h₀ h₁ G c rev p f g
  have hm : ∀ rev : Bool, ∀ p : Name B, Own M p → ∀ f : Name B, Own M f →
    ∀ g : Name B, Own M g → Own M (joined rev p f g) ∧
    ∀ z : Name B, Own M z → ∀ G : Generic M B, In G z (joined rev p f g) ↔ In G z p ∧
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧ ∃ v : Name B, Own M v ∧
        Same G z (pair x v) ∧ In G (link rev x y) f ∧ In G (pair y v) g := by
    rintro (_|_)
    · exact h₀
    · exact h₁
  induction p using Quotient.inductionOn with
  | _ p =>
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        obtain ⟨ho,ht⟩ := hm rev _ p.property _ f.property _ g.property
        refine ⟨value G _ ho,fun z => Quotient.inductionOn z ?_⟩
        rintro ⟨a,ha⟩
        refine (ht a ha G).trans (and_congr_right fun _ => ?_)
        constructor
        · rintro ⟨x,hx,y,hy,v,hv,e,h₁,h₂⟩
          refine ⟨value G _ hx,value G _ hy,value G _ hv,value_eq.mpr e,?_,h₂⟩
          cases rev <;> exact h₁
        · rintro ⟨x,y,v,e,h₁,h₂⟩
          induction x using Quotient.inductionOn with
          | _ x =>
            induction y using Quotient.inductionOn with
            | _ y =>
              induction v using Quotient.inductionOn with
              | _ v =>
                refine ⟨_,x.property,_,y.property,_,v.property,value_eq.mp e,?_,h₂⟩
                cases rev <;> exact h₁

theorem ordered_inj (c : PairClosed M B) (x y z t : World G) :
    ordered c x y = ordered c z t → x = z ∧ y = t := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      induction z using Quotient.inductionOn with
      | _ d =>
        induction t using Quotient.inductionOn with
        | _ f =>
          intro h
          have e := pair_eq.mp (value_eq.mp h)
          exact ⟨value_eq.mpr e.1,value_eq.mpr e.2⟩

theorem Joins.rekey {l : Laws G} (hj : Joins G l.pairs) (rev : Bool)
    {a b d f g : World G}
    (h : ∀ x, Belongs x a → (∃ y, Belongs y b ∧ along l.pairs rev f x y) ∧
      ∀ y z, along l.pairs rev f x y → along l.pairs rev f x z → y = z)
    (hg : FunctionOn l.pairs b d g) :
    ∃ t, FunctionOn l.pairs a d t ∧ ∀ x y, Belongs x a → along l.pairs rev f x y →
      ∀ v, Edge l.pairs t x v ↔ Edge l.pairs g y v := by
  obtain ⟨p,_,_,hp,_⟩ := l.full a d
  obtain ⟨t,ht⟩ := hj rev p f g
  have e (x y : World G) (hx : Belongs x a) (he : along l.pairs rev f x y) (v : World G) :
      Edge l.pairs t x v ↔ Edge l.pairs g y v := by
    constructor
    · intro hv
      obtain ⟨_,u,r,z,eq,hr,hz⟩ := (ht _).mp hv
      obtain ⟨rfl,rfl⟩ := ordered_inj _ _ _ _ _ eq
      exact (h x hx).2 _ _ he hr ▸ hz
    · intro hv
      exact (ht _).mpr ⟨(hp _).mpr ⟨x,v,hx,(edge_parts hg hv).2,rfl⟩,x,y,v,rfl,he,hv⟩
  refine ⟨t,⟨fun z hz => (hp _).mp ((ht z).mp hz).1,fun x hx => ?_⟩,e⟩
  obtain ⟨y,hy,he⟩ := (h x hx).1
  obtain ⟨⟨v,hv,ev⟩,hu⟩ := hg.2 y hy
  exact ⟨⟨_,hv,(e x y hx he v).mpr ev⟩,fun a b ha hb =>
    hu _ _ ((e x y hx he _).mp ha) ((e x y hx he _).mp hb)⟩


end IU1794.Extension.Internal
end

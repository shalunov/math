import IU611MinFailure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem denseCovers (ka : OD M u u a) (k : Conditions M u a s)
    (w : Dense M s d) (od : OD M u u d) (hx : M.mem x a) :
    ∃ p, M.mem p d ∧ M.mem x p := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨r,g⟩ := separate a (P:=fun x => ¬ ∃ p, M.mem p d ∧ M.mem x p) (by repeat' foStep)
  have xr := (g _).mpr ⟨hx,miss⟩
  have orr : OD M u u r := by
    apply odFromTwo ka od
      (P:=fun a d r => ∀ x, M.mem x r ↔ M.mem x a ∧ ¬ ∃ p, M.mem p d ∧ M.mem x p)
    · intro α E A D R va vd vr;repeat' pureStep
    exact fun t => ⟨fun l => z.ext _ _ (fun i => (l i).trans (g i).symm),fun e => e.symm ▸ g⟩
  have hr := (k _).mpr ⟨fun _ e => ((g _).mp e).1,fun e => z.empty_spec _ (e ▸ xr),orr⟩
  obtain ⟨p,hp,l⟩ := w.2 _ hr
  obtain ⟨y,hy,_⟩ := z.foundation p ((k _).mp (w.1 _ hp)).2.1
  exact ((g _).mp (l _ hy)).2 ⟨_,hp,hy⟩

def Omission (M : Sets.{u}) [ZF M] (u t : M.obj) :=
  ∃ a s b f, MinimalBad M u t a ∧ a ≠ M.empty ∧ OD M u u a ∧
    Conditions M u a s ∧ Requirements M u s b ∧
    M.AtMost a M.omega ∧ M.AtMost s M.omega ∧ M.AtMost b M.omega ∧
    (∀ x d, M.mem x a → M.mem d b → ∃ p, M.mem p d ∧ M.mem x p) ∧
    GenericChain M s b a f ∧
    ¬ ∃ x, ∀ i, M.mem i M.omega → M.mem x (M.app f i)

theorem omission (ad : ADPlus M) (hc : Cantor M c) (ot : OD M u u t)
    (tr : M.isTrans t) (small : M.AtMost t M.omega) (hx : M.mem x t)
    (nx : ¬ OD M u u x) : Omission M u t := by
  obtain ⟨a,h,k,ne⟩ := minimalBadSet ot tr hx nx
  obtain ⟨s,l⟩ := conditionsExist u a
  obtain ⟨b,w⟩ := requirementsExist u s
  have ca := atMostTrans (subsetInj (a:=a) (fun _ e => ((h _).mp e).1)) small
  have cs := conditionsSmall ad.ad ca l
  have cb := requirementsSmall ad.ad cs w
  have cover (x d) (hx : M.mem x a) (hd : M.mem d b) :=
    denseCovers k l ((w _).mp hd).1 ((w _).mp hd).2 hx
  have init := (l a).mpr ⟨fun _ e => e,ne,k⟩
  obtain ⟨f,g,e⟩ := genericAvoiding ad.dc hc (atMostTrans cs (omegaSmall M)) ca cb
    (avoidBad h l) (fun _ m => ((w _).mp m).1) init
  refine ⟨a,s,b,f,h,ne,k,l,w,ca,cs,cb,cover,g,?_⟩
  rintro ⟨x,u⟩
  have v := u _ z.infinity.1.1
  rw [g.2.1] at v
  obtain ⟨i,hi,r⟩ := e _ v
  exact r (u _ hi)

def TaggedOmission (M : Sets.{u}) [ZF M] (s b u : M.obj) :=
  ∃ a t w, M.mem a s ∧ TC M a t ∧ M.AtMost t M.omega ∧ Tag M u (M.app b a) w ∧
    Ordinals M w ∧ OD M w w a ∧ OD M w w t ∧
    (∀ x, OD M u (M.app b a) x ↔ OD M w w x) ∧ Omission M w t

theorem taggedOmission (ad : ADPlus M) (hc : Cantor M c)
    (data : PatternData M c p s d f b u) (o : M.Ordinal d)
    (bad : CountableException M s b u) : TaggedOmission M s b u := by
  obtain ⟨a,t,w,x,ha,ht,sm,tag,_,_,_,hx,nx⟩ := bad
  obtain ⟨v,l,hv,oa,ot,shift⟩ := data.atRoot o ha ht
  obtain rfl := tag.unique l
  exact ⟨a,t,_,ha,ht,sm,tag,hv,oa,ot,shift,omission ad hc ot ht.2.1 sm hx nx⟩

def PatternGap (M : Sets.{u}) [ZF M] (c p r s : M.obj) :=
  ∃ d f b u, Separates M c r d f ∧ RealImage M c d ∧
    (∀ θ, IsTheta M c θ → M.mem d θ) ∧ PatternData M c p s d f b u ∧
    TaggedOmission M s b u

theorem patternGap (ad : ADPlus M) (hc : Cantor M c) (h : PatternException M c p r s) :
    PatternGap M c p r s := by
  obtain ⟨_,_,_,_,sep,sm,lt,k,l⟩ := h
  exact ⟨_,_,_,_,sep,sm,lt,k,taggedOmission ad hc k sep.1 l⟩

end IU611.Hjorth

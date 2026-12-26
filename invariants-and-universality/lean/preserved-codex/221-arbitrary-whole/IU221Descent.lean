import IU221Sections
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


theorem degree_domain (M : Model.{u}) (I : M.obj) :
    ∃ D, ∀ z, M.mem z D ↔ DegreesAt M I z := by
  let Z := M.power (M.power M.omega)
  let B := M.sUnion (M.pair I Z)
  have d : D (base M) (DegreesAt M I) := by unfold DegreesAt ArrayOf; fu
  obtain ⟨T,h⟩ := sep (M.power (M.power (M.power B))) d
  refine ⟨T,fun z => (h z).trans ⟨And.right,fun e => ⟨?_,e⟩⟩⟩
  apply (M.power_spec _ _).mpr
  intro u hu
  obtain ⟨i,hi,rfl⟩ := (e.1 u).mp hu
  apply pair_bound
  · exact (M.union_spec _ _).mpr ⟨I,(M.pair_spec _ _ _).mpr (.inl rfl),hi⟩
  apply (M.union_spec _ _).mpr
  refine ⟨Z,(M.pair_spec _ _ _).mpr (.inr rfl),?_⟩
  obtain ⟨x,hx⟩ := e.2 i hi
  rw [← hx]
  apply (M.power_spec _ _).mpr
  intro t ht
  obtain ⟨y,rfl,_⟩ := (degree_spec x t).mp ht
  exact (M.power_spec _ _).mpr y.sub

def paste (M : Model.{u}) (I H t s : M.obj) :=
  array M I (fun i => read M (if M.mem i H then t else s) i)

theorem pasted (M : Model.{u}) (I H t s : M.obj) :
    ArrayOf M I (fun i => read M (if M.mem i H then t else s) i) (paste M I H t s) :=
  array_spec (by fu)

theorem pasteD (I H s : M.obj) (u : V A f) :
    V A (fun z => paste M I H (f z) s) := by
  apply V.pick (r:=fun z => ArrayOf M I
    (fun i => read M (if M.mem i H then f z else s) i)) (V.const _)
  unfold ArrayOf; fu

theorem pasted_at {s t : M.obj} (d : DegreesAt M I s) (b : DegreesAt M H t) :
    DegreesAt M I (paste M I H t s) := by
  have e := pasted M I H t s
  constructor
  · intro z
    rw [e]
    exact ⟨fun ⟨i,h,r⟩ => ⟨i,h,by rw [array_read e h,r]⟩,
      fun ⟨i,h,r⟩ => ⟨i,h,by rw [array_read e h] at r; exact r⟩⟩
  intro i hi
  rw [array_read e hi]
  split
  · exact b.2 _ ‹_›
  · exact d.2 _ hi

theorem graph_paste (f : Into M I Y F) (H : M.obj) {s : M.obj} (ds : DegreesAt M I s) :
    ∃ G, Into M H Y G ∧
      ∀ t, DegreesAt M H t → read M G t = read M F (paste M I H t s) := by
  obtain ⟨B,hB⟩ := degree_domain M H
  let q (t) := read M F (paste M I H t s)
  have d : V (base M) q := (V.const F).rd (pasteD I H s (V.root _))
  have g := array_spec (I:=B) d
  refine ⟨array M B q,⟨fun z => ?_,fun t ht => ?_⟩,fun t ht => array_read g ((hB _).mpr ht)⟩
  · rw [g]
    constructor
    · rintro ⟨t,h,r⟩
      exact ⟨t,(hB _).mp h,by rw [array_read g h,r]⟩
    rintro ⟨t,h,r⟩
    rw [array_read g ((hB _).mpr h)] at r
    exact ⟨t,(hB _).mpr h,r⟩
  · rw [array_read g ((hB _).mpr ht)]
    exact f.2 _ (pasted_at ds ht)

theorem blend_degrees {n : N M} (_u : M.sub H I)
    (h : ∀ z, M.mem z H ↔ M.mem z I ∧ serial M e z < n) (a : M.obj) (x y : Real M) :
    paste M I H (degrees H e a x) (degrees I e a y) = degrees I e a (blend n x y) := by
  apply array_eq (pasted _ _ _ _ _) (drawn _ _ _ _)
  intro i hi
  have eq : stripe (blend n x y) (serial M e i) =
      if M.mem i H then stripe x (serial M e i) else stripe y (serial M e i) := by
    apply Real.by_bit
    intro j
    rw [stripe_bit,blend_bit,lo_cp]
    split
    next k => rw [ite_eq_left ((h _).mpr ⟨hi,k⟩),stripe_bit]
    next k => rw [ite_eq_right (fun v => k ((h _).mp v).2),stripe_bit]
  unfold X
  rw [sample_at hi,eq]
  split
  next v => rw [degrees,array_read (drawn _ _ _ _) v,X,sample_at v]
  next => rw [degrees,array_read (drawn _ _ _ _) hi,X,sample_at hi]

def ConullOn (P : Real M → Prop) :=
  ∃ E : Real M, Small E ∧ ∀ x, ¬ AllOpen E x → P x

def Factors (I e a Y F : M.obj) (T : (Real M → Prop) → Prop) :=
  ∃ H G, M.sub H I ∧ FiniteIn M H ∧ Into M H Y G ∧
    T (fun x => cell I e a F x = cell H e a G x)

theorem descend (h : Numbered M I e) (f : Into M I Y F)
    {T : (Real M → Prop) → Prop} (m : ∀ P Q, T P → (∀ x, P x → Q x) → T Q)
    (k : ∃ n y, T (Link I e a F n y)) : Factors I e a Y F T := by
  obtain ⟨n,y,w⟩ := k
  obtain ⟨H,u,t,v⟩ := finite_preimage h n
  obtain ⟨G,g,z⟩ := graph_paste f H (draw_degrees M I a (sample I e y))
  refine ⟨H,G,u,t,g,m _ _ w (fun x r => ?_)⟩
  exact r.trans ((congrArg (read M F) (blend_degrees u v a x y).symm).trans
    (z (degrees H e a x) (draw_degrees _ _ _ _)).symm)

theorem category_head (ad : AD M) (h : Numbered M I e) (a : M.obj)
    (p : Partition M Y) (f : Into M I Y F) :
    Factors I e a Y F ResidualOn := by
  apply descend h f _ (category_link ad p f e a)
  rintro P Q ⟨V,d,u⟩ k
  exact ⟨V,d,fun x hx => k x (u _ hx)⟩

end IU221FO

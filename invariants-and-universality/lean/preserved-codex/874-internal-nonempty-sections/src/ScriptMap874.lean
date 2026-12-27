import Script874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}

variable (z : ZF B.toSets) {s : Fn B} {R x y : B.obj}
include z

theorem script_map (fst : Bool) (hs : Inside s) (hr : IU.SmallTests.PowerOf R B.omega B.omega) :
    ∃ g, IU.SmallTests.MapTo g R R ∧ ∀ a b, IU.SmallTests.Get g a b →
      B.mem a R ∧ Graph (send fst s (val B a)) b := by
  obtain ⟨g,e⟩ := IU823FO.replace R ((V.root B).ord (send_d fst hs (FnV.rd (V.root B))).graph)
  have u {a b} (h : IU.SmallTests.Get g a b) :
      B.mem a R ∧ b = graphOf (send fst s (val B a)) := by
    obtain ⟨t,k,j⟩ := (e _).mp (sm_get.mp h)
    obtain ⟨rfl,w⟩ := op_inj (M:=B) j
    exact ⟨k,w⟩
  have r (a b) (h : IU.SmallTests.Get g a b) : B.mem a R ∧ Graph (send fst s (val B a)) b := by
    obtain ⟨m,rfl⟩ := u h
    exact ⟨m,(send_in fst hs ⟨_,maps_val z ((sm_map z).mp ((hr a).mp m))⟩).graph⟩
  refine ⟨g,⟨⟨?_,?_,fun _ _ _ h k => (u h).2.trans (u k).2.symm⟩,?_⟩,r⟩
  · intro t ht
    obtain ⟨a,m,rfl⟩ := (e t).mp ht
    exact ⟨_,_,m,sm_order _ _⟩
  · exact fun x hx => ⟨_,sm_get.mpr ((e _).mpr ⟨x,hx,rfl⟩)⟩
  · exact fun a b h => (hr _).mpr ((sm_map z).mpr (graph_map z (r a b h).2))

theorem sm_same (a : Graph p x) (b : Graph q y) (i : N B) :
    IU.SmallTests.SameAt x y i.v ↔ p i = q i := by
  constructor
  · exact fun h => N.ext (h _ _ (sm_get.mpr ((a _).mpr ⟨i,rfl⟩)) (sm_get.mpr ((b _).mpr ⟨i,rfl⟩)))
  · intro e j k f g
    rw [← z.app_eq (graph_map z a) (sm_get.mp f),← z.app_eq (graph_map z b) (sm_get.mp g),
      graph_app z a,graph_app z b,e]

omit z in
theorem sm_play {W : B.obj} (a : Graph p x) (b : Graph q y) :
    (∃ t, pairPlay p q t ∧ B.mem t W) ↔ IU.SmallTests.Get W x y := by
  constructor
  · rintro ⟨t,⟨u,v,c,d,rfl⟩,m⟩
    rw [c.eq a,d.eq b] at m
    exact sm_get.mpr m
  · exact fun e => ⟨_,⟨_,_,a,b,rfl⟩,sm_get.mp e⟩

#print axioms script_map
#print axioms sm_same
#print axioms sm_play
end IU874.Link

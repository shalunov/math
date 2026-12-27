import IU631ThinClass
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {κ B W : M.obj}
def OnTags (M : Model.{u}) (κ : M.obj) (P : Family M) :=
  ∀ x i a c d, P x i a c d → M.mem a κ ∧ M.mem c κ ∧ M.mem d κ

theorem manySmall (l : Linear M κ) (ord : OrderedLaw M κ) (baire : BaireLaw M)
    {p : N M} {P : Family M} (dp : CodedFamily M P) (tags : OnTags M κ P)
    (inv : ∀ x y, Twin p x y → ∀ i a c d, P x i a c d ↔ P y i a c d)
    (sm : ∀ i a c d, Small p (fun x => P x i a c d)) :
    Small p (fun x => ∃ i a c d, P x i a c d) := by
  obtain ⟨I,e⟩ := familySet dp κ
  have h := unionByReadout l ord baire p I (by
    intro x y t r a c d
    rw [e,e,inv x y t]) (by
    intro r a c d
    exact shrink (sm (asN M r) a c d) (fun x hx => ((e _ _ _ _ _).mp hx).2.2.2.2))
  apply shrink h
  rintro x ⟨i,a,c,d,hx⟩
  obtain ⟨u,v,w⟩ := tags x i a c d hx
  exact ⟨i.v,a,c,d,(e _ _ _ _ _).mpr ⟨i.ok,u,v,w,by rwa [asN_v]⟩⟩

theorem fiberCoded (M : Model.{u}) (κ B W : M.obj) (p : N M) (a c d : M.obj) (z : Real M) :
    Coded (Fiber M κ B W p a c d z) :=
  fiberD (V.const _) (V.const _) (V.const _) (Num.const _)
    (V.const _) (V.const _) (V.const _) (RV.const _) (RV.view (V.root M))

theorem exclusive (ord : OrderedLaw M κ) (baire : BaireLaw M) (hw : Functional M W)
    {p : N M} {a c d : M.obj} {z z' : Real M}
    (h : Heavy M κ B W z p a c d) (h' : Heavy M κ B W z' p a c d) : cls z = cls z' := by
  have e (u : Real M) (g : Heavy M κ B W u p a c d) :=
    binaryGeneric (p:=p) g.1.2.1 ord (fiberCoded M κ B W p a c d u)
      (fun _ _ t => invariant t) g.2
  obtain ⟨T,t,i⟩ := e z h
  obtain ⟨U,r,j⟩ := e z' h'
  obtain ⟨x,v,w⟩ := baire p T U t r
  exact fiberUnique (p:=p) (κ:=κ) (b:=B) (a:=a) (c:=c) (d:=d) (x:=x)
    hw (Classical.byContradiction fun n => i x n v)
      (Classical.byContradiction fun n => j x n w)

theorem heavyInv {x y : Real M} (e : Tail x y) (p : N M) (a c d : M.obj) :
    Heavy M κ B W x p a c d ↔ Heavy M κ B W y p a c d := by
  have j : Fiber M κ B W p a c d x = Fiber M κ B W p a c d y := by
    funext t
    unfold Fiber
    rw [(clsEq _ _).mpr e]
  unfold Heavy
  rw [j]

theorem heavyCoded (M : Model.{u}) (κ B W : M.obj) :
    CodedFamily M (fun x i a c d => Heavy M κ B W (col x 0) i a c d) := by
  unfold CodedFamily ix
  repeat' first | with_reducible apply heavyD | cat1

theorem light (l : Linear M κ) (ord : OrderedLaw M κ) (baire : BaireLaw M)
    (B : M.obj) (hw : Functional M W) :
    ∃ z : Real M, ∀ p a c d, Small p (Fiber M κ B W p a c d z) := by
  have sm (i : N M) (a c d : M.obj) :
      Small (target M) (fun x => Heavy M κ B W (col x 0) i a c d) := by
    by_cases h : ∃ z, Heavy M κ B W z i a c d
    · obtain ⟨z,h⟩ := h
      exact shrink (classSmall z) fun _ g => (clsEq _ _).mp (exclusive ord baire hw g h)
    · exact shrink (classSmall (view M M.empty)) fun _ g => (h ⟨_,g⟩).elim
  have out := manySmall (p:=target M) l ord baire (heavyCoded M κ B W)
    (fun _ _ _ _ _ g => ⟨g.1.2.1,g.1.2.2.1,g.1.2.2.2.1⟩)
    (fun _ _ e => heavyInv (e _ (targetSlot M))) sm
  obtain ⟨T,t,omitAll⟩ := out
  obtain ⟨x,hx,_⟩ := baire _ _ _ t t
  refine ⟨col x 0,?_⟩
  intro p a c d
  by_cases fit : Fits M κ B p a c d
  · exact Classical.byContradiction fun n => omitAll x ⟨p,a,c,d,fit,n⟩ hx
  · have all (j : N M) (y : Real M) : Test (bound M M.omega (M.power M.omega)) j y :=
      insidePair j.ok ((M.power_spec _ _).mpr y.sub)
    exact ⟨_,⟨fun _ _ _ => ⟨0,fun _ _ => all _ _⟩,
      fun j y _ => ⟨y,fun _ _ _ _ => Iff.rfl,all j y⟩⟩,fun _ g => (fit g.1).elim⟩

theorem commonCoded (M : Model.{u}) (κ B W : M.obj) (p : N M) (z : Real M) :
    CodedFamily M (fun x _ a c d => Fiber M κ B W p a c d z x) := by
  unfold CodedFamily ix
  repeat' cat1

theorem simultaneousEscape (l : Linear M κ) (ord : OrderedLaw M κ) (baire : BaireLaw M)
    (B : M.obj) (hw : Functional M W) :
    ∃ z : Real M, ∀ p, Small p (Common M κ B W p z) := by
  obtain ⟨z,h⟩ := light l ord baire B hw
  refine ⟨z,fun p => ?_⟩
  have out := manySmall (p:=p) l ord baire (commonCoded M κ B W p z)
    (fun _ _ _ _ _ g => ⟨g.1.2.1,g.1.2.2.1,g.1.2.2.2.1⟩)
    (fun _ _ e _ _ _ _ => invariant e) (fun _ => h p)
  exact shrink out fun _ g => ⟨0,g⟩
end IU631FO

import CostTransfer1636

/-! Select one actual small host of the specified kind per realized
record. The index set, family and embeddings are all internal sets. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}

def SmallReduct {V : Ultra A} (Q : Obj V → Obj V → Obj V → Prop) (X F G : Obj V) :=
  Binary X F ∧ Binary X G ∧ Q X F G ∧ ∃ J, Inj J X (reals V)

def HostAt {V : Ultra A} (Q : Obj V → Obj V → Obj V → Prop) (E i w : Obj V) :=
  ∃ X F G, w = opair X (opair F G) ∧ Binary X F ∧ Binary X G ∧ Q X F G ∧
    ∃ J R, Inj J X (reals V) ∧ Edge E i R ∧ Record J F G R

def ReductCover {V : Ultra A} (Q : Obj V → Obj V → Obj V → Prop) (I H : Obj V) :=
  (∃ D, Arr H I D) ∧
  (∀ i w, Edge H i w → ∃ X F G, w = opair X (opair F G) ∧ SmallReduct Q X F G) ∧
  ∀ X F G, SmallReduct Q X F G → ∃ i ∈ I, ∃ Y B C,
    Edge H i (opair Y (opair B C)) ∧ ∃ L, Inj L X Y ∧ PreservesOp L F B ∧ PreservesOp L G C

def UpperBound {V : Ultra A} (Q : Obj V → Obj V → Obj V → Prop) :=
  ∃ I H, Sub I (card V theta) ∧ ReductCover Q I H

def LocalClass (Q : ∀ V : Ultra A, Obj V → Obj V → Obj V → Prop) :=
  ∀ x f g, Local fun V => Q V (obj V x) (obj V f) (obj V g)

variable {Q : ∀ V : Ultra A, Obj V → Obj V → Obj V → Prop}

theorem LocalClass.at_index (q : LocalClass Q) (e i w : Name A) :
    Local (fun V => HostAt (Q V) (obj V e) (obj V i) (obj V w)) := by
  unfold HostAt
  open SectionName in
    exact Local.ex fun x => Local.ex fun f => Local.ex fun g =>
      ((raw w).equal ((raw x).ordered ((raw f).ordered (raw g)))).and
        (((raw x).binary (raw f)).and (((raw x).binary (raw g)).and
        ((q x f g).and (Local.ex fun j => Local.ex fun r =>
          ((raw j).injective (raw x) re).and (((raw e).edge (raw i) (raw r)).and
            ((raw j).record (raw f) (raw g) (raw r)))))))

theorem count_reducts (a : Arithmetic U) (q : LocalClass Q) : UpperBound (Q U) := by
  obtain ⟨E,s,_⟩ := real_records a
  obtain ⟨e,rfl⟩ := onto U E
  obtain ⟨D,hD⟩ := onto U (card U theta)
  obtain ⟨i,hi⟩ := Local.cut (S := fun V x => ∃ w, HostAt (Q V) (obj V e) x w)
    (fun x => Local.ex fun w => q.at_index e x w) D
  have ih (x) : x ∈ obj U i ↔ x ∈ card U theta ∧ ∃ w, HostAt (Q U) (obj U e) x w := by
    rw [hi,hD]
  obtain ⟨W,H,b,k⟩ := Local.choose_graph (Q := fun V => HostAt (Q V) (obj V e))
    (q.at_index e) U (obj U i) (fun x hx => ((ih x).mp hx).2)
  refine ⟨_,H,fun x hx => ((ih x).mp hx).1,⟨W,b⟩,?_,?_⟩
  · intro x w hw
    obtain ⟨X,F,G,r,f,g,c,J,_,j,_⟩ := k _ _ hw
    exact ⟨X,F,G,r,f,g,c,_,j⟩
  intro X F G guest
  obtain ⟨f,g,c,J,j⟩ := guest
  obtain ⟨R,hr,r⟩ := record_exists J F G
  obtain ⟨x,hx,ex⟩ := s.2 R hr
  have ix := (ih x).mpr ⟨hx,_,X,F,G,rfl,f,g,c,J,R,j,ex,r⟩
  obtain ⟨w,_,ew⟩ := b.value ix
  obtain ⟨Y,B,C,rfl,_,_,_,K,T,l,et,t⟩ := k x w ew
  rw [s.1.unique et ex] at t
  obtain ⟨m,n⟩ := same_record j.1 r t
  obtain ⟨L,u,v⟩ := matching j l f m
  exact ⟨x,ix,Y,B,C,ew,L,u,transfer_op l v m,transfer_op l v n⟩
end IU.Model1636.Extension

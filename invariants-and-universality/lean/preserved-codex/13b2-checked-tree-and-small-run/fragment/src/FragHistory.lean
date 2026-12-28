import FragLive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

namespace Read
open BinaryNames

structure History (V : ZFCModel.{0}) (T F R g : V.obj) : Prop where
  nodes : ∀ z, V.mem z g ↔ ∃ x y, V.mem x T ∧ Gives V T F x y ∧ z = V.ordered x y
  outputs : ∀ y, V.mem y R ↔ ∃ x, V.mem x T ∧ Gives V T F x y

variable {R : V.obj}

theorem history (t : V.isTrans T) (F : V.obj) : ∃ R g, History V T F R g := by
  obtain ⟨B,d⟩ := V.cut T (push T (V.env F)) (fun s => ∃ y, Gives V (s 1) (s 2) (s 0) y)
    (by apply D.some; exact gives_def V 2 3 1 0)
  change ∀ x, V.mem x B ↔ V.mem x T ∧ ∃ y, Gives V T F x y at d
  obtain ⟨φ,e⟩ := gives_def V 2 3 1 0
  let env := push T (V.env F)
  have eq (x y) : φ.holds V.mem (push y (push x env)) ↔ Gives V T F x y := e _
  obtain ⟨R,r⟩ := V.laws.replacement φ env B (by
    intro x h
    obtain ⟨a,y,k⟩ := (d x).mp h
    exact ⟨y,(eq _ _).mpr k,fun _ j => same t a ((eq _ _).mp j) k⟩)
  have out (y) : V.mem y R ↔ ∃ x, V.mem x T ∧ Gives V T F x y := by
    rw [r]
    exact exists_congr fun x => ⟨fun ⟨a,m⟩ => ⟨((d _).mp a).1,(eq _ _).mp m⟩,
      fun ⟨a,m⟩ => ⟨(d _).mpr ⟨a,y,m⟩,(eq _ _).mpr m⟩⟩
  obtain ⟨g,s⟩ := V.relate T R env (fun e => Gives V (e 2) (e 3) (e 0) (e 1))
    (gives_def V 5 6 0 1)
  change V.Rel T R g (Gives V T F) at s
  refine ⟨R,g,?_,out⟩
  intro z
  constructor
  · intro h
    obtain ⟨x,y,m,n,rfl⟩ := s.1 _ h
    exact ⟨_,_,m,(s.2 _ _ m n).mp h,rfl⟩
  rintro ⟨x,y,a,m,rfl⟩
  exact (s.2 _ _ a ((out _).mpr ⟨_,a,m⟩)).mpr m

theorem History.edge (h : History V T F R g) :
    V.atPair g x y ↔ V.mem x T ∧ Gives V T F x y := by
  constructor
  · intro w
    obtain ⟨i,j,a,b,e⟩ := (h.nodes _).mp w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨a,b⟩
  exact fun ⟨a,b⟩ => (h.nodes _).mpr ⟨_,_,a,b,rfl⟩

theorem History.run (h : History V T F R g) (t : V.isTrans T) : Run V T F g := by
  intro x y a b
  obtain ⟨f,w,l⟩ := (h.edge.mp b).2
  obtain ⟨p,q⟩ := w x y a l
  constructor
  · intro i m
    obtain ⟨v,n⟩ := p _ m
    exact ⟨v,h.edge.mpr ⟨stays t a m,_,w,n⟩⟩
  intro v
  rw [q]
  apply exists_congr
  intro i
  apply and_congr_right
  intro m
  have c := stays t a m
  constructor
  · exact fun n => h.edge.mpr ⟨c,_,w,n⟩
  intro z
  obtain ⟨j,n⟩ := p _ m
  exact same t c (y := j) ⟨_,w,n⟩ (h.edge.mp z).2 ▸ n
end Read

end IU13B2.Dyadic.Fragment

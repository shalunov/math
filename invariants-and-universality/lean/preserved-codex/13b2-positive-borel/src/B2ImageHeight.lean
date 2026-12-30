import B2CheckRecognition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {I : V.obj → Prop}

theorem classElementary.checkExact
    (e : classElementary V.mem I (sharpLiteralConstructible V B))
    (d : ∀ x y, I x → V.mem y x → I y)
    (a : I M.carrier) (l : I M.edges) (g : Generic O S)
    (yc : sharpLiteralConstructible V B y) : initialImage M g I (check M g y) ↔ I y := by
  refine ⟨?_,checked_in_initial e a g⟩
  rintro ⟨x,i,v⟩
  have pc := e.1 _ a
  have lc := e.1 _ l
  have xc := e.1 _ i
  obtain ⟨u,uc,w⟩ := properLabel.exists (M := M) true pc yc
  have z : g.name u = g.name x := (properLabel.val (M := M) g w).trans v.symm
  obtain ⟨p,m,r⟩ := (sharp_marked_actual_ordinary_truth M g pc lc (.eq 0 1) (push u (V.env x))
    (inner_push (w := V.env x) (fun _ => xc) uc)).mp z
  have c : I p := d _ _ a ((M.valid _).mpr (g.valid _ m))
  have q : ∀ j, I (recognitionParameters M p x j) :=
    inner_push (inner_push (inner_push (w := V.env x) (fun _ => i) l) c) a
  obtain ⟨y',j,s⟩ := e.witnessIn q recognizeCheck yc
    ((recognizeCheck.spec (g.valid _ m) pc lc xc yc).mpr ⟨u,uc,w,r⟩)
  have eq := (checkInclusion M g).inj y' y
    ((recognizeCheck.read pc lc xc (e.1 _ j) g m s).trans v)
  exact eq ▸ j

theorem imageCut.extendNames
    (e : imageCut V (sharpLiteralConstructible V B) I k U)
    (pc : V.mem M.carrier U) (lc : V.mem M.edges U) (g : Generic O S)
    (d : V.sub T U) :
    ∃ Z, imageCut (extension M g) (sharpMarkedGenericImage M g B)
      (packetValue M g T) (check M g k) Z := by
  obtain ⟨Z,w,t,q⟩ := lift_set_cut e.2.2.2 e.1 pc lc g
  refine ⟨Z,t,?_,?_,q⟩
  · rintro _ ⟨i,m,rfl⟩
    exact (w _).mpr ⟨_,d _ m,rfl⟩
  intro y o
  obtain ⟨x,ox,rfl⟩ := sharp_original_no_new_ordinals M g _ o
  have r := e.2.2.2.checkExact (fun _ _ a b => e.1 _ a _ b) pc lc g
    (sharp_literal_constructible_all_ordinals V B ox)
  exact (w _).trans (r.trans ((e.2.2.1 _ ox).trans ((checkInclusion M g).mem _ _).symm))

end IU13B2.Dyadic.InternalTree.Loom

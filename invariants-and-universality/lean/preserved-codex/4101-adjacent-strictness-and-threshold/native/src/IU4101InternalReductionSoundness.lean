import IU4101InternalAddressMaskBank
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103
universe u
variable {V : Type u} [Membership V V]

def GroundRealization (P G w X B E L V' p : V) : Prop :=
  ∃ F x S : V, DirectedFilter P G F ∧ p ∈ F ∧ x ∈ X ∧ IU4101.Eval w B E L x S ∧
    ∀ n : V, n ∈ S ↔ n ∈ w ∧ ∃ q : V, q ∈ F ∧ val V' n q

theorem realized_output_reads {w F O V' S k : V}
    (hit : ∀ n : V, n ∈ S ↔ n ∈ w ∧ ∃ q : V, q ∈ F ∧ val V' n q) :
    IU4101.Reads w O S k ↔ ∃ q : V, q ∈ F ∧ OutputTruth w O V' k q := by
  constructor
  · rintro ⟨n,nw,on,ns⟩
    obtain ⟨_,p,pf,px⟩ := (hit n).mp ns
    exact ⟨p,pf,n,nw,on,px⟩
  · rintro ⟨p,pf,n,nw,on,px⟩
    exact ⟨n,nw,on,(hit n).mpr ⟨nw,p,pf,px⟩⟩

theorem realized_reduction_dictionary_constraints (H : ZF V)
    {P G w X B E L O V' C c T d D K Atom : V}
    (fr : Frame P G)
    (ma : IU4101.Matrix w E) (ml : IU4101.Matrix w L) (wf : IU4101.Founded w E)
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val V' n p ↔ NorTruth P G E Atom V' n p)
    (total : graph d (el X) (row C c))
    (on : IU4101.OnCode w B T d E L O)
    (dict : IU4101.Dictionary w D K C c T)
    (ground : ∀ p : V, p ∈ P → GroundRealization P G w X B E L V' p) :
    (∀ n p : V, n ∈ w → p ∈ P → ∃ q k : V, q ∈ P ∧ Below G q p ∧
      k ∈ w ∧ val D n k ∧ OutputTruth w O V' k q) ∧
    (∀ j k p : V, j ∈ w → k ∈ w → p ∈ P → val K j k →
      OutputTruth w O V' j p → OutputTruth w O V' k p → False) := by
  have admitsOn (x S : V) (xx : x ∈ X) (sx : IU4101.Eval w B E L x S) :
      IU4101.Admits w D K (fun i => IU4101.Reads w O S i) := by
    obtain ⟨y,dy⟩ := IU4103.total total xx
    obtain ⟨J,jx,raw⟩ := on x y dy
    have eq := IU4101.evalAgreement H ma ml wf jx sx (fun _ _ => Iff.rfl)
    subst J
    obtain ⟨R,rs,rr⟩ := IU4101.readSet H w O S
    have a := (dict R rs).mpr ⟨y,(typed total dy).2,fun k kw =>
      (raw k kw).trans (rr k kw).symm⟩
    exact ⟨fun n nw => by
      obtain ⟨k,kw,dk,kr⟩ := a.1 n nw
      exact ⟨k,kw,dk,(rr k kw).mp kr⟩,
      fun j k jw kw jk jR kR => a.2 j k jw kw jk ((rr j jw).mpr jR) ((rr k kw).mpr kR)⟩
  constructor
  · intro n p nw pp
    obtain ⟨F,x,S,fil,pf,xx,sx,hit⟩ := ground p pp
    obtain ⟨k,kw,nk,kR⟩ := (admitsOn x S xx sx).1 n nw
    obtain ⟨q,qf,kq⟩ := (realized_output_reads hit).mp kR
    obtain ⟨r,rf,rp,rq⟩ := fil.2 p q pf qf
    have rr := fil.1 r rf
    exact ⟨r,k,rr,rp,kw,nk,outputTruth_down fr ev rr rq kq⟩
  · intro j k p jw kw pp jk jp kp
    obtain ⟨F,x,S,_,pf,xx,sx,hit⟩ := ground p pp
    exact (admitsOn x S xx sx).2 j k jw kw jk
      ((realized_output_reads hit).mpr ⟨p,pf,jp⟩)
      ((realized_output_reads hit).mpr ⟨p,pf,kp⟩)

end IU4101CodedForce

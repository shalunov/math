import IU4101ChartVirtualIngress
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def OutputTruth (w O X k p : V) : Prop :=
  ∃ n : V, n ∈ w ∧ val O k n ∧ val X n p

def outputTruthF (w O X k p : Nat) : IU4102.F :=
  ex (both (.mem 0 (w+1)) (both (valF (O+1) (k+1) 0) (valF (X+1) 0 (p+1))))

theorem outputTruthS (s : Nat → V) (w O X k p : Nat) :
    sat (outputTruthF w O X k p) s ↔ OutputTruth (s w) (s O) (s X) (s k) (s p) := by
  simp only [outputTruthF,OutputTruth,exS,andS,sat,valS,push]

theorem outputTruth_down {P G w E T X O k p q : V} (fr : Frame P G)
    (eq : ∀ n : V, n ∈ w → ∀ p' : V, val X n p' ↔ NorTruth P G E T X n p')
    (qp : q ∈ P) (le' : Below G q p) (hit : OutputTruth w O X k p) :
    OutputTruth w O X k q := by
  obtain ⟨n,nw,v,b⟩ := hit
  exact ⟨n,nw,v,(eq n nw q).mpr (nor_downward fr ((eq n nw p).mp b) qp le')⟩

theorem output_dictionary (H : ZF V) {P G F w E T X O D K S C i B : V}
    (fr : Frame P G) (fil : DirectedFilter P G F)
    (meet : ∀ D' : V, Dense P G D' → ∃ p : V, p ∈ F ∧ p ∈ D')
    (ev : ∀ n : V, n ∈ w → ∀ p : V, val X n p ↔ NorTruth P G E T X n p)
    (hit : ∀ n : V, n ∈ S ↔ n ∈ w ∧ ∃ p : V, p ∈ F ∧ val X n p)
    (dict : IU4101.Dictionary w D K C i B)
    (level : ∀ n p : V, n ∈ w → p ∈ P → ∃ q k : V, q ∈ P ∧
      Below G q p ∧ k ∈ w ∧ val D n k ∧ OutputTruth w O X k q)
    (separation : ∀ j k p : V, j ∈ w → k ∈ w → p ∈ P → val K j k →
      OutputTruth w O X j p → OutputTruth w O X k p → False) :
    ∃ y : V, row C i y ∧ ∀ k : V, k ∈ w → (row B k y ↔ IU4101.Reads w O S k) := by
  obtain ⟨r,rsub,read⟩ := IU4101.readSet H w O S
  have out (k : V) (kw : k ∈ w) :
      k ∈ r ↔ ∃ p : V, p ∈ F ∧ OutputTruth w O X k p := by
    refine (read k kw).trans ⟨?_,?_⟩
    · rintro ⟨n,nw,on,ns⟩
      obtain ⟨_,p,pf,px⟩ := (hit n).mp ns
      exact ⟨p,pf,n,nw,on,px⟩
    · rintro ⟨p,pf,n,nw,on,px⟩
      exact ⟨n,nw,on,(hit n).mpr ⟨nw,p,pf,px⟩⟩
  have admits : IU4101.Admits w D K (el r) := by
    constructor
    · intro n nw
      obtain ⟨A,hA⟩ := sep H P (fun p => ∃ k : V,
        k ∈ w ∧ val D n k ∧ OutputTruth w O X k p)
        (ex (both (.mem 0 2) (both (valF 3 4 0) (outputTruthF 2 5 6 0 1))))
        (push w (push D (push n (push O fun _ => X))))
        (by intros; simp only [exS,andS,sat,valS,outputTruthS,push])
      have dens : Dense P G A := by
        intro p pp
        obtain ⟨q,k,qp,qle,kw,dk,xt⟩ := level n p nw pp
        exact ⟨q,qp,qle,(hA q).mpr ⟨qp,k,kw,dk,xt⟩⟩
      obtain ⟨q,qf,qa⟩ := meet A dens
      obtain ⟨_,k,kw,dk,kt⟩ := (hA q).mp qa
      exact ⟨k,kw,dk,(out k kw).mpr ⟨q,qf,kt⟩⟩
    · intro j k jw kw jk jr kr
      obtain ⟨p,pf,jp⟩ := (out j jw).mp jr
      obtain ⟨q,qf,kq⟩ := (out k kw).mp kr
      obtain ⟨t,tf,tp,tq⟩ := fil.2 p q pf qf
      have tP := fil.1 t tf
      exact separation j k t jw kw tP jk
        (outputTruth_down fr ev tP tp jp) (outputTruth_down fr ev tP tq kq)
  obtain ⟨y,yc,yr⟩ := (dict r rsub).mp admits
  exact ⟨y,yc,fun k kw => (yr k kw).trans (read k kw)⟩

end IU4101CodedForce

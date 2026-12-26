import Host843
import Singular843
import IU844Binary
import IU844Cuts
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
open IU844 (NExpTwo Arithmetic pow2 App)
open IU821FO (Cyl Card Agree own cyl_eq agreeCyl bit_one)

theorem bridge (M : Model.{u}) : IU844.Bridge M.empty M.omega :=
  ⟨host M,M.empty_spec,sameOmega M⟩

def arithmetic (M : Model.{u}) : Arithmetic M.obj :=
  ⟨M.omega,M.empty,(1 : N M).v,host M,sameOmega M,M.empty_spec,succ842 _⟩

def num844 (i : N M) : IU844.Num (arithmetic M) := ⟨i.v,i.ok⟩

theorem exp844 (i : N M) : NExpTwo i.v (IU821FO.pow i).v := by
  let A := arithmetic M
  let f (j : IU844.Num A) := num844 (IU821FO.pow (⟨j.val,j.mem⟩ : N M))
  have inp : Inside (fun n : N M => IU821FO.pow n) :=
    graph_exists (IU821FO.stretchD (Num.const _) (Num.norm (V.root _)))
  obtain ⟨p,hp⟩ := inp
  let R (a : M.obj) := ∃ b, App p a b ∧ NExpTwo a b
  have e : ∀ j : IU844.Num A, pow2 j = f j := by
    refine IU844.Num.induction (fun j : IU844.Num A => pow2 j = f j) R ?_ ?_ ?_ ?_
    · unfold R
      repeat' first | apply IU844.FO.expTwo | in_step
    · intro j
      let n : N M := ⟨j.val,j.mem⟩
      have app : App p j.val (f j).val := (edge842 _ _ _).mpr ((hp _).mpr ⟨n,rfl⟩)
      constructor
      · intro eq
        exact ⟨_,app,eq ▸ IU844.pow2_exp j⟩
      · rintro ⟨b,ab,hb⟩
        obtain ⟨k,hk⟩ := (hp _).mp ((edge842 _ _ _).mp ab)
        obtain ⟨e1,e2⟩ := op_inj (M:=M) hk
        have en : n = k := N.ext e1
        subst k
        rw [e2] at hb
        exact IU844.Num.pow_eq _ _ hb
    · rw [IU844.pow2_zero]
      apply IU844.Num.ext
      change (1 : N M).v = (IU821FO.stretch 1 (0 : N M)).v
      rw [IU821FO.stretch_zero]
    intro j ih
    rw [IU844.pow2_next,ih]
    apply IU844.Num.add_eq
    let n : N M := ⟨j.val,j.mem⟩
    have ns : (⟨(j+1).val,(j+1).mem⟩ : N M) = S n :=
      N.ext ((host M).succUnique (IU844.Num.succ j) (succ842 _))
    change IU844.NAdd _ _ (IU821FO.stretch 1 (⟨(j+1).val,(j+1).mem⟩ : N M)).v
    rw [ns,IU821FO.stretch_s]
    let a := IU821FO.pow n
    change IU844.NAdd a.v a.v (idx (plus a a)).val
    rw [idx_add]
    exact (bridge M).add _ _
  have a := IU844.pow2_exp (num844 i)
  rw [e] at a
  exact a

theorem dyadic844 (i : N M) :
    IU844.Dyadic M.omega i.v (IU842.Mass.real (fraction 1 i)).val := by
  let Lk := bridge M
  let d := idx (IU821FO.pow i)
  refine ⟨_,d.nat,exp844 i,?_⟩
  intro t
  constructor
  · intro ht
    obtain ⟨a,b,na,⟨nb,ne⟩,o⟩ := (IU842.Mass.real (fraction 1 i)).ok.1 _ ht
    let p := IU842.Q.ofRat (sameZF M) (a:=a) (b:=b) ⟨na,nb,ne⟩
    have v := (IU842.Mass.rational p (fraction 1 i)).mp ⟨t,ht,o⟩
    change p.n*d < idx (1 : N M)*p.d at v
    rw [idx1,one_mul] at v
    exact ⟨_,_,_,Lk.rat p o,(p.n*d).nat,Lk.mul p.n d,v⟩
  · rintro ⟨a,b,c,⟨na,nb,ne,o⟩,nc,pr,lt⟩
    let p := IU842.Q.ofRat (sameZF M) (a:=a) (b:=b) ⟨na,nb,Lk.nonempty.mp ne⟩
    obtain rfl := pr.unique (Lk.mul p.n d) Lk.zf Lk.hw nc (p.n*d).nat
    apply (Lk.below p o).mpr
    apply (IU842.Mass.rational p (fraction 1 i)).mpr
    change p.n*d < idx (1 : N M)*p.d
    rw [idx1,one_mul]
    exact lt

theorem fair_cyl {m x a : M.obj} (hm : Coin M m) (n : N M)
    (xc : M.mem x (C M)) (ca : IU842.cyl (C M) n.v x a) :
    IU842.mass (sameZF M) m a = IU842.Mass.real (fraction 1 n) := by
  let u : Real M := ⟨x,(M.power_spec M.omega x).mp xc⟩
  apply hm.2 n 1 (fun w => w = Cyl u n) (Card.one (fun _ => Iff.rfl))
    (fun _ e => ⟨u,e⟩) a (fun r hr => ((ca r).mp hr).1)
  intro t
  refine (ca t.v).trans (and_iff_right (real_mem t) |>.trans ?_)
  constructor
  · intro h
    apply cyl_eq
    intro j hj
    unfold bit
    exact if_congr (h _ hj).symm rfl rfl
  · intro eq j hj
    let k : N M := ⟨j,(sameZF M).natSub n.ok j hj⟩
    have ag : Agree u t n := agreeCyl (by rw [← eq]; exact own _ _)
    exact bit_one.symm.trans ((congrArg (fun v => v = 1) (ag k hj)).to_iff.trans bit_one)
end IU843FO

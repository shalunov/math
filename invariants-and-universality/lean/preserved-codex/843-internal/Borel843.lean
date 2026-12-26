import Exact843
import Represent843
open IU842
noncomputable section
namespace IU843FO
universe u
variable {V : Type u} [S : L.Structure V] {z w X m ν i x a b s r U : V}
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200

def NamedCylinder (w X U f i A : V) :=
  ∃ n x p, N w n ∧ op n x p ∧ G f p i ∧ cyl X n x A ∧ sub A U

variable (Z : ZF z w)
include Z

theorem open_preimage (fs : fn s (members X) (members X))
    (cb : ∀ n x a b, N w n → cyl X n x a → inverseImage s a b → bor w X b)
    (opU : opens w X U) (pre : inverseImage s U b) : bor w X b := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨f,mf,inj⟩ := Z.countableTree
  let P := fun i B => ∀ r, e r B ↔
    ∃ A x, NamedCylinder w X U f i A ∧ G s r x ∧ e x A
  have u (i A B) (a : NamedCylinder w X U f i A) (b : NamedCylinder w X U f i B) :
      A = B := by
    obtain ⟨n,x,p,_,o,pi,ca,_⟩ := a
    obtain ⟨m,y,q,_,o',qi,cb,_⟩ := b
    obtain rfl := inj _ _ _ pi qi
    obtain ⟨rfl,rfl⟩ := ZF.opUnique o o'
    exact Z.cylUnique ca cb
  obtain ⟨g,fg,pg⟩ := Z.assign w P (by unfold P; fm) (bor w X) (by
    intro i _
    obtain ⟨B,pb⟩ := Z.sep X (fun r => ∃ A x, NamedCylinder w X U f i A ∧ G s r x ∧ e x A)
      (by fm)
    have v : P i B := fun r => (pb _).trans (and_iff_right_of_imp
      fun ⟨_,_,_,sx,_⟩ => (fs.typed sx).1)
    exact ⟨B,v,fun c h => Z.ext fun x => (h x).trans (v x).symm⟩) (by
      intro i B _ hB
      by_cases ex : ∃ A, NamedCylinder w X U f i A
      · obtain ⟨A,hA⟩ := ex
        obtain ⟨n,x,_,ni,_,_,ca,_⟩ := id hA
        apply cb n x A B ni ca
        intro r
        refine (hB r).trans ⟨?_,fun ⟨v,rv,va⟩ => ⟨A,v,hA,rv,va⟩⟩
        rintro ⟨T,v,ht,rv,vt⟩
        exact ⟨v,rv,u i T A ht hA ▸ vt⟩
      have eq : B = z := Z.ext fun r => iff_of_false
        (fun h => let ⟨A,_,ha,_⟩ := (hB r).mp h; ex ⟨A,ha⟩) (Z.empty _)
      subst B
      exact Z.compactBorel (Z.emptyCompact X))
  obtain ⟨D,bd,un⟩ := (Z.borelField X).unions g fg
  suffices b = D from this.symm ▸ bd
  apply Z.ext
  intro t
  rw [pre,un]
  constructor
  · rintro ⟨x,tx,xu⟩
    obtain ⟨n,nn,all⟩ := opU.2 x xu
    obtain ⟨a,an,ax⟩ := Z.trace x n
    obtain ⟨p,o⟩ := Z.opExists n a
    obtain ⟨i,pi⟩ := mf.val ⟨n,a,nn,an,o⟩
    have ni := (mf.typed pi).2
    obtain ⟨B,ib⟩ := fg.val ni
    obtain ⟨A,hA⟩ := Z.cylExists X n a
    have au : sub A U := fun _ h =>
      let ⟨yc,ay⟩ := (hA _).mp h
      all _ yc (ax.symm.trans ay)
    exact ⟨i,B,ni,ib,(((pg _ _).mp ib).2 t).mpr
      ⟨A,x,⟨n,a,p,nn,o,pi,hA,au⟩,tx,(hA x).mpr ⟨opU.1 _ xu,ax⟩⟩⟩
  · rintro ⟨i,B,_,ib,tb⟩
    obtain ⟨A,x,⟨_,_,_,_,_,_,_,au⟩,tx,xa⟩ := (((pg _ _).mp ib).2 t).mp tb
    exact ⟨x,tx,au _ xa⟩

def BorelMap (w X s : V) :=
  fn s (members X) (members X) ∧ ∀ a b, bor w X a → inverseImage s a b → bor w X b

omit Z in
theorem borel_sampler {M : IU823FO.Model.{u}} {m ν s : M.obj}
    (hm : Coin M m) (pn : prob M.empty M.omega (allY (C M)) (C M) ν)
    (sample : Sampling M.empty M.omega (C M) m ν s) :
    BorelMap M.omega (C M) s := by
  have zf := host M
  obtain ⟨E,dom,gen⟩ := (bridge M).sigma (C M)
  have maps : IU844.Maps s (C M) (C M) := maps844 ((maps842 _ _ _).mp sample.1)
  have lm : IU844.LawMap (C M) (C M) E E s := by
    apply IU844.LawMap.of_open zf gen.1 gen maps
    intro A B op pre
    apply (dom B).2
    apply open_preimage (sameZF M) sample.1 _ op
    · exact fun x => (pre x).trans (exists_congr fun _ => and_comm)
    · exact fun _ _ _ _ ni ca ab => (cylinder_exact (sameZF M) (M.power_spec M.omega)
        hm.1 (fine_coin hm) pn sample ni ca ab).1
  refine ⟨sample.1,fun a b ba pre => (dom _).1 (lm.2 _ _ ((dom _).2 ba) ?_)⟩
  exact fun x => (pre x).trans (exists_congr fun _ => and_comm)

end IU843FO

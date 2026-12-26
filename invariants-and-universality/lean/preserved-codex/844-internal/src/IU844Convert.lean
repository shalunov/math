import IU844Link
import ICPlus
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


structure Bridge (z w : M) : Prop where
  zf : ZF M
  ez : EmptySet z
  hw : Omega w

namespace Bridge
variable (Lk : Bridge z w)
theorem donor (Lk : Bridge z w) : IU842.ZF z w := Lk.zf.donor Lk.ez Lk.hw
include Lk

theorem nonempty : InhabitedSet X ↔ X ≠ z := by
  refine ⟨fun ⟨i,h⟩ eq => Lk.ez _ (eq ▸ h),fun ne => ?_⟩
  exact Classical.byContradiction (fun h => ne (Lk.zf.emptyUnique (fun x a => h ⟨x,a⟩) Lk.ez))

theorem mul (a b : IU842.NN Lk.donor) : NMul a.val b.val (a*b).val := by
  obtain ⟨_,f,⟨mf,inj⟩,onto⟩ := IU842.NN.mul a b
  obtain ⟨P,hP⟩ := Lk.zf.product a.val b.val
  have m : Maps f P (a*b).val := fromFn mf hP (fun _ => Iff.rfl)
  refine ⟨P,hP,Equip.inverse (X := P) (Y := (a*b).val) ⟨f,⟨m,?_⟩,inj⟩ Lk.zf⟩
  intro i hi
  obtain ⟨x,xi⟩ := onto i hi
  exact ⟨x,m.1.domain xi,xi⟩

theorem add (a b : IU842.NN Lk.donor) : NAdd a.val b.val (a+b).val := by
  obtain ⟨f,mf,hf⟩ := (IU842.NN.Code.const a).add .ident
  have gf := (seq_maps.mp mf).1
  let P := fun i => ∀ u, App f i u → NAdd a.val i u
  have d : PredD (fun v : Fin 1 → M => P (v 0)) := by
    unfold P
    repeat' first | apply FO.add | in_step
  refine Lk.zf.inductionOn Lk.hw P d ?_ ?_ _ b.nat _ (hf b)
  · intro x e u p
    have ex := Lk.zf.emptyUnique e Lk.ez
    subst x
    have t : App f z a.val := by
      have q : App f z (a+0).val := hf 0
      rwa [add_zero] at q
    obtain rfl := gf.unique p t
    exact NAdd.zero Lk.zf _ Lk.ez
  · intro i j iw sj ih u p
    let k : IU842.NN Lk.donor := ⟨i,iw⟩
    obtain rfl := Lk.zf.succUnique sj k.step
    obtain rfl := gf.unique p (hf k.next)
    have t := ih _ (hf k)
    exact t.succ Lk.zf k.step (by dsimp only; rw [IU842.NN.addNext]; exact (a+k).step)

theorem rat (r : IU842.Q Lk.donor) (o : Ordered r.n.val r.d.val p) :
    Fraction w r.n.val r.d.val p :=
  ⟨r.n.nat,r.d.nat,Lk.nonempty.2 r.ratOf.2.2,o⟩

theorem present (rp : Rational w p) : ∃ q : IU842.Q Lk.donor, Ordered q.n.val q.d.val p := by
  obtain ⟨a,b,aw,bw,bn,op⟩ := rp
  exact ⟨IU842.Q.ofRat Lk.donor (a := a) (b := b) ⟨aw,bw,Lk.nonempty.1 bn⟩,op⟩
end Bridge


end IU844

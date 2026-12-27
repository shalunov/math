import ChartLabels874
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
open IU.SmallTests
open IU.SmallTests.DMeasure
open IU821FO (Cyl pow stretch)
open IU892Transfer (native bits Fair)
variable {X : Type u} [L.Structure X] {w mu c a b s x y K T : X}
variable (Z : IU.SmallTests.ZF X) (hw : Omega w)
local notation "R" => native Z hw


def redeem (M : Model.{u}) (W : M.obj) (j i : N M) : M.obj :=
  pick M.empty (fun x => M.mem x W ∧ Cyl (tape (val M x)) j = i)

theorem dredeem {v : Γ → N B} (W : B.obj) (j : N B) (dv : Num A v) :
    V A (fun t => redeem B W j (v t)) :=
  V.pick (r:=fun t x => B.mem x W ∧ Cyl (tape (val B x)) j = v t) (V.const _)
    (((V.last A).mem (V.const _)).and
      ((IU821FO.cylD (FnV.rd (V.last A)).tape (Num.const _)).eq dv.up))

theorem redeem_spec (hb : Binary b) (j : N R) (hs : PowerOf s j.v b)
    (hx : MapTo x w b) :
    let u := redeem R s j (Cyl (bits Z hw x) j)
    u ∈ₘ s ∧ Sub u x ∧ Cyl (bits Z hw u) j = Cyl (bits Z hw x) j := by
  obtain ⟨v,t,p,q⟩ := word_of_tape Z hw hb j hs hx
  have f : redeem R s j (Cyl (bits Z hw x) j) = v := by
    apply pick_spec (p:=fun a => (native Z hw).mem a s ∧ Cyl (tape (val R a)) j = Cyl (bits Z hw x) j) ⟨t,q⟩
    exact fun y h => same_label Z hw hb j ((hs _).mp h.1) ((hs _).mp t) (h.2.trans q.symm)
  dsimp only
  rw [f]
  exact ⟨t,p,q⟩

theorem payment (hb : Binary b) (hc : PowerOf c w b) (h : Fair Z hw mu c)
    (aK : BorelSet K c w) (d : N R) (p : PositiveAt mu K (1 : N R).v (pow d).v)
    (j : N R) (hs : PowerOf s j.v b) :
    ∃ g : X → X, V (base R) g ∧
      (∀ t, t ∈ₘ s → ∃ u i y, u ∈ₘ s ∧ i ∈ₘ (pow d).v ∧ y ∈ₘ K ∧ Sub u y ∧
        OP (g t) u i) ∧
      ∀ t t', t ∈ₘ s → t' ∈ₘ s → g t = g t' → t = t' := by
  obtain ⟨P,u,f,send,inj⟩ := paid_embedding Z hw ⟨_,hb,hc⟩ h aK d p j
  obtain ⟨v,l⟩ := IU821FO.level_count d
  let idx := IU821FO.index (val R v) (pow d)
  let raw := fun t => val R f (Cyl (bits Z hw t) j)
  let g := fun t => (native Z hw).ordered (redeem R s j (lo (raw t))) (idx (hi (raw t))).v
  have q : Num (base R) raw := (FnV.rd (V.const f)).call
    (IU821FO.cylD (FnV.rd (V.root R)).tape (Num.const _))
  have di : Inside idx := IU821FO.index_in (fnVal R v) (pow d)
  have data (t) (m : t ∈ₘ s) :
      ∃ y, y ∈ₘ K ∧ lo (raw t) = Cyl (bits Z hw y) j ∧
      IU821FO.Level d (hi (raw t)) ∧ raw t = cp (lo (raw t)) (hi (raw t)) := by
    obtain ⟨a,b',e,r,k⟩ := send _ (show IU821FO.Level j (Cyl (bits Z hw t) j) from ⟨_,rfl⟩)
    obtain ⟨y,w,r'⟩ := u _ r
    have z : raw t = cp a b' := e
    exact ⟨y,w,by rw [z,lo_cp,r'],by rw [z,hi_cp]; exact k,by rw [z,lo_cp,hi_cp]⟩
  refine ⟨g,(dredeem s j q.lo).ord ((FnV.fixed di).call q.hi).v,?_,?_⟩
  · intro t m
    obtain ⟨y,w,r,k,_⟩ := data t m
    have a := redeem_spec Z hw hb j hs ((hc y).mp (aK.1 _ w))
    unfold g
    rw [r]
    exact ⟨_,_,y,a.1,(l.recovers k).1,w,a.2.1,IU892Transfer.ordered Z hw _ _⟩
  · intro t t' m m' e
    obtain ⟨y,w,r,k,b1⟩ := data t m
    obtain ⟨y',w',r',k',b2⟩ := data t' m'
    obtain ⟨a1,a2⟩ := op_inj (M:=R) e
    rw [r,r'] at a1
    have lo' : lo (raw t) = lo (raw t') := by
      rw [r,r',← (redeem_spec Z hw hb j hs ((hc y).mp (aK.1 _ w))).2.2,
        ← (redeem_spec Z hw hb j hs ((hc y').mp (aK.1 _ w'))).2.2,a1]
    have hi' : hi (raw t) = hi (raw t') :=
      (l.recovers k).2.symm.trans ((congrArg (val R v) (N.ext a2)).trans (l.recovers k').2)
    exact same_label Z hw hb j ((hs _).mp m) ((hs _).mp m')
      (inj _ _ ⟨_,rfl⟩ ⟨_,rfl⟩ (b1.trans ((congrArg₂ cp lo' hi').trans b2.symm)))

#print axioms redeem_spec
#print axioms payment
end IU874.Link

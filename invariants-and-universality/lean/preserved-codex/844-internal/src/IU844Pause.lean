import IU844Node
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b q τ B A g D F G r t s p i j n k x d m H code coin S Z f y z : M}
set_option maxHeartbeats 29000000
set_option maxRecDepth 7200

def Route (w c S D f F r : M) : Prop :=
  Maps f w w ∧ Maps F w w ∧ r ∈ᵐ c ∧ ∃ p, Maps p w w ∧
    Follows w S p False ∧ Demands D f p ∧ Answers w D p F r

def Pause (w c S D code n i s : M) : Prop :=
  n ∈ᵐ i ∧ i ∈ᵐ w ∧ Maps s i w ∧ ∀ f F r, Route w c S D f F r → PrefixEq s f i →
    MatchAt w D code i n r

def BoundWord (w c S D i s x : M) : Prop :=
  ∀ f F r, Route w c S D f F r → PrefixEq s f i → ∀ j e, j ∈ᵐ i → App F j e → e ∈ᵐ x

theorem FO.route (w c S D : M) : Internal₃ (Route w c S D) := by
  intro α f F r hf hF hr
  unfold Route
  repeat' first | apply FO.maps | apply FO.follows | apply FO.demands | apply FO.answers | in_step

theorem FO.pause (w c S D code : M) : Internal₃ (Pause w c S D code) := by
  intro α n i s hn hi hs
  unfold Pause
  repeat' first | apply FO.maps | apply FO.route | apply FO.pref | apply FO.matchAt | in_step

theorem FO.boundWord (w c S D : M) : Internal₃ (BoundWord w c S D) := by
  intro α i s x hi hs hx
  unfold BoundWord
  repeat' first | apply FO.route | apply FO.pref | in_step

structure Arena (w c b S Z D code H z : M) : Prop where
  zf : ZF M
  hw : Omega w
  tb : Two b
  cb : FuncSpace w b c
  hd : DoubleRun w D
  hh : Histories w H
  mc : Maps code H w
  inj : InjectiveGraph code
  zero : EmptySet z
  win : Wins w Z S False
  runs : ∀ f, Maps f w w → ∃ F r, Route w c S D f F r

theorem Wins.route (win : Wins w Z S False) (zf : ZF M) (hw : Omega w)
    (hd : DoubleRun w D) (pay : SparsePayoff w c q τ A g D code Z) (mf : Maps f w w) :
    ∃ F r, Route w c S D f F r := by
  obtain ⟨p,mp,fl,dem⟩ := win.feed zf hw hd mf
  obtain ⟨F,r,mF,rc,ans,_⟩ := win.progress pay mp fl
  exact ⟨F,r,mf,mF,rc,p,mp,fl,dem,ans⟩

namespace Arena
variable (a : Arena w c b S Z D code H z)
include a

theorem tape (rc : r ∈ᵐ c) : Maps r w w :=
  ((a.cb r).1 rc).widen (a.tb.sub a.zf a.hw)

theorem agree (u : Route w c S D f F r) (v : Route w c S D g G t)
    (iw : i ∈ᵐ w) (eq : PrefixEq f g i) : PrefixEq F G i ∧ PrefixEq r t i := by
  obtain ⟨mf,mF,rc,p,mp,fp,dem,ans⟩ := u
  obtain ⟨_,mG,tc,q,mq,fq,dem',ans'⟩ := v
  obtain ⟨j,dj⟩ := a.hd.1.1.total iw
  have e := dem.before dem' a.zf a.hw a.hd a.win mp mq fp fq mf dj eq
  exact ans.read ans' a.zf a.hw a.hd mq mF mG (a.tape rc) (a.tape tc) dj e

theorem valid (pay : SparsePayoff w c q τ A g D code Z) (u : Route w c S D f F r) :
    Settled w q τ A g D code F r ∧
    (∀ i e, App F i e → i ∈ᵐ e) ∧
    ∀ i x e, App f i x → App F i e → x ∈ᵐ e := by
  obtain ⟨mf,mF,rc,p,mp,fp,dem,ans⟩ := u
  obtain ⟨G,t,mG,tc,ans',cl,st⟩ := a.win.progress pay mp fp
  have same : ∀ n, n ∈ᵐ w → PrefixEq F G n ∧ PrefixEq r t n := by
    intro n nw
    obtain ⟨i,di⟩ := a.hd.1.1.total nw
    exact ans.read ans' a.zf a.hw a.hd mp mF mG (a.tape rc) (a.tape tc) di (.refl _ _)
  obtain rfl := a.zf.graph_ext mF.1 mG.1 (by
    intro n nw
    obtain ⟨m,sm,mw⟩ := a.hw.1.2 n nw
    exact (same m mw).1 n sm.mem)
  obtain rfl := a.zf.graph_ext (a.tape rc).1 (a.tape tc).1 (by
    intro n nw
    obtain ⟨m,sm,mw⟩ := a.hw.1.2 n nw
    exact (same m mw).2 n sm.mem)
  refine ⟨st,fun _ _ app => cl.up mp mF a.hd app,?_⟩
  intro i x e fx fe
  obtain ⟨j,dj⟩ := a.hd.1.1.total (mf.1.domain fx)
  exact (cl i j e x dj (dem i j x dj fx) fe).2

theorem pause (nw : n ∈ᵐ w) (iw : i ∈ᵐ w) (ms : Maps s i w) :
    ∃ l u, Pause w c S D code n l u ∧ Sub i l ∧ PrefixEq s u i := by
  obtain ⟨f,mf,sf⟩ := a.zf.extendNat a.hw ms iw
  obtain ⟨F,r,run⟩ := a.runs f mf
  obtain ⟨d,sd,dw⟩ := a.hw.1.2 n nw
  obtain ⟨v,mv,vr⟩ := a.zf.initial (a.tape run.2.2.1) (a.zf.natSub a.hw dw)
  obtain ⟨m,mw,im,dm⟩ := a.zf.upper a.hw iw dw
  obtain ⟨l,lw,ml,tag⟩ := a.hd.repeatTag a.zf a.hw a.mc ((a.hh v).2 ⟨d,dw,mv⟩) mw
  obtain ⟨u,mu,uf⟩ := a.zf.initial mf (a.zf.natSub a.hw lw)
  have il := im.trans ml
  have dl := dm.trans ml
  refine ⟨l,u,⟨dl n sd.mem,lw,mu,?_⟩,il,sf.trans (uf.shorten il).symm⟩
  intro g G t alt ug
  have rt := (a.agree run alt lw (uf.symm.trans ug)).2
  exact ⟨v,d,tag,sd,vr.trans (rt.shorten dl)⟩

theorem boundWord (iw : i ∈ᵐ w) (ms : Maps s i w) :
    ∃ x, x ∈ᵐ w ∧ BoundWord w c S D i s x := by
  obtain ⟨f,mf,sf⟩ := a.zf.extendNat a.hw ms iw
  obtain ⟨F,r,run⟩ := a.runs f mf
  have mF := run.2.1
  have dr : Internal₂ (App F) := fun hj he => FO.app (FO.const F) hj he
  have tt : ∀ j, j ∈ᵐ i → ∃ e, e ∈ᵐ w ∧ App F j e := by
    intro j ji
    have jw := a.zf.natSub a.hw iw j ji
    obtain ⟨e,je⟩ := mF.1.total jw
    exact ⟨e,mF.2 j e jw je,je⟩
  obtain ⟨x,xw,bnd⟩ := a.zf.finiteBound a.hw iw _ dr tt
  refine ⟨x,xw,?_⟩
  intro g G t alt sg j e ji ge
  obtain ⟨u,ux,fu⟩ := bnd j ji
  have eq := (a.agree run alt iw (sf.symm.trans sg)).1
  exact mF.1.unique fu ((eq j ji e).2 ge) ▸ ux

end Arena
end IU844

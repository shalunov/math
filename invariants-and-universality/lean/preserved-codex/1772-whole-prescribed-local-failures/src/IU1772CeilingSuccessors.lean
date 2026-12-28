import IU1772CeilingDouble
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem step_power (W : Space M) (H : Hyp M D L) (nm : n ∈ M) (inf : Infinite M n) :
    ∃ t ∈ M, Next M n t ∧ Infinite M t ∧
    ∃ X, Pow M n X ∧ Below M X t ∧ Below M t X := by
  obtain ⟨t,tm,h,X,xm,po,e⟩ := H.gch n nm inf
  have it : Infinite M t := ⟨h.2.1,fun f =>
    inf.2 ⟨inf.1.1,f.2.2 _ h.1,fun _ k => f.2.2 _ (h.2.1.1.1 _ h.1 _ k)⟩⟩
  have px : Pow M n X := ⟨xm,fun a =>
    ⟨fun m => ⟨W.down xm m,fun _ k => (po a (W.down xm m)).mp m _ k⟩,
      fun m => (po a m.1).mpr (fun _ k => m.2 k)⟩⟩
  obtain ⟨f,fm,j,onto⟩ := e
  have xt : Below M X t := ⟨f,fm,j⟩
  have idx : Indexed M X := ⟨xm,t,tm,it,xt⟩
  refine ⟨t,tm,h,it,X,px,xt,?_⟩
  let R := pairSep (fun y x => pair x y ∈ f) t X
  have v := two fm tm
  have rm : R ∈ M := relation W tm xm v _ (Test.edge W Slot.new Slot.new.up (parameter v 0).up.up)
  refine thin_relation W tm idx rm ?_ ?_
  · intro y yt
    obtain ⟨x,xX,k⟩ := onto y yt
    exact ⟨x,xX,rel_pair.mpr ⟨yt,xX,k⟩⟩
  exact fun _ _ _ h k => (j.1.2 _ (rel_pair.mp h).2.1).unique
    (rel_pair.mp h).2.2 (rel_pair.mp k).2.2

theorem self_index (W : Space M) (sm : s ∈ M) (hs : Infinite M s) : Indexed M s :=
  ⟨sm,s,sm,hs,identity_below W sm (fun _ k => k)⟩

theorem square_above (W : Space M) (H : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (sm : s ∈ M) (hs : Infinite M s) (os : O ⊆ s) :
    ∃ n ∈ M, s ∈ n ∧ Infinite M n ∧ Below M (prod n n) n := by
  obtain ⟨κ,km,a,ik,X,p,xk,kx⟩ := step_power W H sm hs
  obtain ⟨n,nm,b,u,Y,q,yn,ny⟩ := step_power W H km ik
  obtain ⟨A,r⟩ := W.power p.1
  have sq := double_square W H om o (self_index W sm hs) os p r
  have na := compose_injections W nm q.1 r.1 ny (power_inj W km p.1 q r kx)
  have an := compose_injections W r.1 q.1 nm (power_inj W p.1 km r q xk) yn
  have upper := times W nm r.1 nm r.1 na na
  exact ⟨n,nm,u.1.1.1 _ b.1 _ a.1,u,compose_injections W (W.prod nm nm)
    (W.prod r.1 r.1) nm upper (compose_injections W (W.prod r.1 r.1) r.1 nm sq an)⟩

theorem add_one (W : Space M) (nm : n ∈ M) (zm : z ∈ M) (zn : Below M z n)
    (om : O ∈ M) (o : Digits O) (on' : O ⊆ n) : Below M (insert z z) n := by
  obtain ⟨m,w⟩ := room W om o nm on'
  obtain ⟨f,fm,fn,inj⟩ := compose_injections W zm nm m zn w
  have sub {x y} (h : pair x y ∈ f) : x ∈ z ∧ y ∈ n ∧ y ≠ (∅ : ZFSet.{u}) := by
    obtain ⟨k,u⟩ := pair_mem_prod.mp (fn.1 h)
    exact ⟨k,(mem_sdiff.mp u).1,fun e => (mem_sdiff.mp u).2 (mem_singleton.mpr e)⟩
  let g := insert (pair z ∅) f
  have eq (x y : ZFSet.{u}) : pair x y ∈ g ↔ (x = z ∧ y = ∅) ∨ pair x y ∈ f := by
    simp only [g,mem_insert_iff,pair_inj]
  have nil : (∅ : ZFSet.{u}) ∈ n := on' (o.mem 0)
  refine ⟨g,insert_mem W (W.pairing zm (W.down nm nil)) fm,⟨?_,?_⟩,?_⟩
  · intro d l
    rcases mem_insert_iff.mp l with rfl|k
    · exact pair_mem_prod.mpr ⟨mem_insert _ _,nil⟩
    obtain ⟨x,xz,y,yn,rfl⟩ := mem_prod.mp (fn.1 k)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ xz,(mem_sdiff.mp yn).1⟩
  · intro x l
    rcases mem_insert_iff.mp l with rfl|k
    · refine ⟨∅,(eq _ _).mpr (.inl ⟨rfl,rfl⟩),?_⟩
      intro y h
      rcases (eq _ _).mp h with r|r
      · exact r.2
      exact (mem_asymm (sub r).1 (sub r).1).elim
    obtain ⟨y,p,r⟩ := fn.2 _ k
    refine ⟨y,(eq _ _).mpr (.inr p),fun a h => r a ?_⟩
    exact ((eq _ _).mp h).resolve_left (fun u => (show x ∉ x from fun j => mem_asymm j j)
      (by rw [u.1] at k; exact u.1.symm ▸ k))
  intro x y u p q
  rcases (eq _ _).mp p with l|l <;> rcases (eq _ _).mp q with r|r
  · exact l.1.trans r.1.symm
  · exact ((sub r).2.2 l.2).elim
  · exact ((sub l).2.2 r.2).elim
  exact inj _ _ _ l r

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end

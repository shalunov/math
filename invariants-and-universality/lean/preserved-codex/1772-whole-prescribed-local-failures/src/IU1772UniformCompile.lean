import IU1772UniformEmit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


theorem compile (W : Space N) (om : O ∈ N) (o : Digits O) (fm : F ∈ N)
    (dO : d ∈ O) (p : Prefix O d F) (φ : Sentence) : Compiles N O d F φ := by
  induction φ generalizing F d with
  | eq i j =>
    exact emit W om o fm (fun _ k => k) dO p (o.mem 0) (o.mem i) (o.mem j)
      (.inl rfl) (fun _ k => k) added
  | mem i j =>
    exact emit W om o fm (fun _ k => k) dO p (o.mem 1) (o.mem i) (o.mem j)
      (.inr (.inl rfl)) (fun _ k => k) added
  | conj l r a b =>
    obtain ⟨x,xo,i,io,s,q,L,lm,h,lsub,pl⟩ := a fm dO p
    obtain ⟨y,yo,j,jo,t,r,R,rm,k,rsub,pr⟩ := b lm io h
    have xj := t.2.1 _ (r s.1)
    exact emit W om o rm (fun _ u => t.2.1 _ (r (s.2.1 _ (q u)))) jo k (o.mem 2) xo yo
      (.inr (.inr (.inl ⟨rfl,xj,t.1⟩))) (fun _ u => rsub (lsub u))
      ⟨x,xj,y,t.1,added,parse_mono (fun _ u => included (rsub u)) pl,parse_mono included pr⟩
  | neg φ a =>
    obtain ⟨x,xo,i,io,s,q,L,lm,h,lsub,pl⟩ := a fm dO p
    exact emit W om o lm (fun _ u => s.2.1 _ (q u)) io h (o.mem 3) xo xo
      (.inr (.inr (.inr (.inl ⟨rfl,s.1⟩)))) lsub ⟨x,s.1,x,added,parse_mono included pl⟩
  | ex φ a =>
    obtain ⟨x,xo,i,io,s,q,L,lm,h,lsub,pl⟩ := a fm dO p
    exact emit W om o lm (fun _ u => s.2.1 _ (q u)) io h (o.mem 4) xo xo
      (.inr (.inr (.inr (.inr ⟨rfl,s.1⟩)))) lsub ⟨x,s.1,x,added,parse_mono included pl⟩

theorem complete (W : Space N) (om : O ∈ N) (o : Digits O) (c : Scripts N O C)
    (φ : Sentence) : ∃ z ∈ C, Encodes z φ := by
  have m := W.down om (o.mem 0)
  have p : Prefix O ∅ ∅ := ⟨⟨fun _ h => (notMem_empty _ h).elim,
    fun _ h => (notMem_empty _ h).elim⟩,fun _ h => (notMem_empty _ h).elim⟩
  obtain ⟨i,io,d,dm,s,_,F,fm,q,_,r⟩ := compile W om o m (o.mem 0) p φ
  exact ⟨_,(c.2 _ _).mpr ⟨io,fm,d,dm,s,q⟩,i,F,rfl,r⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end

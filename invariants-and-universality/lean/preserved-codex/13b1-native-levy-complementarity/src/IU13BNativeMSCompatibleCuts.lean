import IU13BNativeMSWeakLabelDomain
import IU13BNativeMSGlobalRankStock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def NativeWeakRawRow (M : ZFCModel.{0}) (F d π i q T j a A B : M.obj) :=
  ∃ X R, PassingWords M F π i q T M.omega M.empty a M.empty M.empty X ∧
    M.Rel X X R (KBLtWord M) ∧ NumberCut M X d j A ∧ OrderCut M R A B

/-- On one actual raw row the finite order cut reads precisely the
same KB comparison. This is a literal relation, not its order type. -/
theorem native_weak_raw_cut_comparison {F d π i q T j a A B x y : M.obj}
    (r : NativeWeakRawRow M F d π i q T j a A B)
    (xa : M.mem x A) (ya : M.mem y A) :
    M.atPair B x y ↔ KBLtWord M x y := by
  obtain ⟨X,R,_,rel,cut,ord⟩ := r
  have xX := ((cut _).mp xa).1
  have yX := ((cut _).mp ya).1
  constructor
  · intro h
    obtain ⟨u,v,_,_,eq,uv⟩ := (ord _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact (rel.2 _ _ xX yX).mp uv
  · intro h
    exact (ord _).mpr ⟨_,_,xa,ya,rfl,(rel.2 _ _ xX yX).mpr h⟩

/-- The original finite raw-cut bank is nested on exactly the
compatible visible keys, and old KB edges are unchanged. All source
cuts use the same actual frozen code and same prefix modulus. -/
theorem native_compatible_weak_raw_cuts
    {F d π i q T H S A B s t : M.obj}
    (loc : WeakRawRosterLocality M F d π i q T H)
    (keys : ∀ a, M.mem a S → ∃ j n z b, WeakStageKey M a j n z b ∧
      M.mem j M.omega ∧ M.mem n M.omega ∧ M.sub (M.app H j) n)
    (raw : ∀ a j n z b, M.mem a S → WeakStageKey M a j n z b →
      NativeWeakRawRow M F d π i q T j b (M.app A a) (M.app B a))
    (ss : M.mem s S) (ts : M.mem t S) (edge : EarlierWeakCandidate M s t) :
    M.sub (M.app A s) (M.app A t) ∧
      ∀ x y, M.mem x (M.app A s) → M.mem y (M.app A s) →
        (M.atPair (M.app B s) x y ↔ M.atPair (M.app B t) x y) := by
  obtain ⟨j,n,z,b,k,m,z',b',keyS,keyT,jk,_,_,bits⟩ := edge
  obtain ⟨j₀,n₀,z₀,b₀,key₀,jw,_,hn⟩ := keys _ ss
  obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique key₀ keyS
  subst j₀
  subst n₀
  subst z₀
  subst b₀
  have low := raw _ _ _ _ _ ss keyS
  have high := raw _ _ _ _ _ ts keyT
  obtain ⟨X,R,p,r,c,o⟩ := low
  obtain ⟨X',R',p',r',c',o'⟩ := high
  obtain ⟨D,Dread⟩ := M.cut X' (push j (M.env d))
    (fun u => ∃ n, M.mem n (u 1) ∧ M.atPair (u 2) (u 0) n) (by sets16410)
  change NumberCut M X' d j D at Dread
  have eq := loc _ _ _ _ _ _ _ jw p p' c Dread (fun a h => bits _ (hn _ h))
  have ks := (keys _ ts)
  obtain ⟨k₀,m₀,z₀,b₀,key₀,kw,_,_⟩ := ks
  obtain ⟨ej,en,ez,ea⟩ := weak_stage_key_unique key₀ keyT
  subst k₀
  subst m₀
  subst z₀
  subst b₀
  have nested : M.sub (M.app A s) (M.app A t) := by
    intro a aA
    obtain ⟨x',w,wj,dw⟩ := (Dread _).mp (eq ▸ aA)
    exact (c' _).mpr ⟨x',w,M.omega_ord.2.1 _ kw _ jk _ wj,dw⟩
  exact ⟨nested,fun x y xa ya =>
    (native_weak_raw_cut_comparison ⟨X,R,p,r,c,o⟩ xa ya).trans
      (native_weak_raw_cut_comparison ⟨X',R',p',r',c',o'⟩ (nested _ xa) (nested _ ya)).symm⟩

end IU13B1.NativeProjection

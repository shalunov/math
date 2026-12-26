import IU892DEnvelopeExtrema
import IU892DMeasureLimits

/-! An internal countability criterion for point masses. The
indices are least codes of isolating words paired with budget denominators. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace DMeasure
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F : M}


open Paste
variable {J W A : M}

def IsolatingCode (J W mu c x k : M) : Prop :=
  ∃ i d s t, PairAt J k i d ∧ Get W i s ∧ Sub s x ∧ Singleton t x ∧ ¬ Budget mu t d ∧
    ∀ y u, y ∈ₘ c → Sub s y → Singleton u y → ¬ Budget mu u d → y = x

theorem codeD {α : Type*} (J W mu c x k : α) :
    D fun e : α → M => IsolatingCode (e J) (e W) (e mu) (e c) (e x) (e k) := by
  unfold IsolatingCode
  apply D.ex; apply D.ex; apply D.ex; apply D.ex
  apply D.conj; apply dPairAt; apply D.conj; apply D.Get
  apply D.conj; apply D.sub; apply D.conj; apply D.Singleton
  apply D.conj; apply D.neg; apply D.Budget
  apply D.all; apply D.all; apply D.imp; apply D.atom; apply D.imp; apply D.sub
  apply D.imp; apply D.Singleton; apply D.imp; apply D.neg; apply D.Budget; apply D.eq

theorem IsolatingCode.unique (hJ : ListsPairs J w) (hW : ListsWords W w) (hy : y ∈ₘ c)
    (hxk : IsolatingCode J W mu c x k) (hyk : IsolatingCode J W mu c y k) : x = y := by
  obtain ⟨i,d,s,_,hi,hs,_,_,_,h⟩ := hxk
  obtain ⟨j,m,u,t,hj,hu,huy,ht,hn,_⟩ := hyk
  obtain ⟨rfl,rfl⟩ := hi.unique hj hJ
  have e := hW.1.2.2 _ _ _ hs hu
  subst u
  exact (h y t hy huy ht hn).symm

theorem countable_of_isolating_codes (Z : ZF M) (hw : Omega w) (hJ : ListsPairs J w)
    (hW : ListsWords W w) (hA : Sub A c) (h : ∀ x, x ∈ₘ A → ∃ k, IsolatingCode J W mu c x k) :
    CountableIn A w := by
  obtain ⟨f,hf,he⟩ := Z.makeMap A w (fun e =>
    IsolatingCode (e (par J)) (e (par W)) (e (par mu)) (e (par c)) (e fstV) (e sndV) ∧
    ∀ i, i ∈ₘ e sndV → ¬ IsolatingCode (e (par J)) (e (par W)) (e (par mu)) (e (par c)) (e fstV) i)
    (by apply D.conj; apply codeD; apply D.all; apply D.imp; apply D.atom; apply D.neg; apply codeD) (by
      intro x hx
      obtain ⟨s,hs⟩ := Z.cut w (fun e => IsolatingCode (e (param J)) (e (param W))
        (e (param mu)) (e (param c)) (e (param x)) (e arg)) (by apply codeD)
      change ∀ i, i ∈ₘ s ↔ i ∈ₘ w ∧ IsolatingCode J W mu c x i at hs
      obtain ⟨k,hk⟩ := h x hx
      have hkw : k ∈ₘ w := by
        obtain ⟨_,_,_,_,⟨_,hg,_⟩,_⟩ := hk
        exact hJ.1.domain hg
      obtain ⟨m,hm,he⟩ := Z.foundation s ⟨k,(hs k).mpr ⟨hkw,hk⟩⟩
      obtain ⟨hmw,hmc⟩ := (hs m).mp hm
      refine ⟨m,⟨hmw,hmc,fun i hi h' => he i hi ((hs i).mpr ⟨hw.closed Z hmw i hi,h'⟩)⟩,?_⟩
      rintro j ⟨hj,hjc,hmin⟩
      rcases hw.trichotomy Z hj hmw with e|e|e
      · exact (he j e ((hs j).mpr ⟨hj,hjc⟩)).elim
      · exact e
      · exact (hmin m e hmc).elim)
  refine ⟨f,hf,fun x y k hx hy => ?_⟩
  exact IsolatingCode.unique hJ hW (hA _ (hf.1.domain hy)) (he _ _ hx).1 (he _ _ hy).1

#print axioms countable_of_isolating_codes
end DMeasure
end IU.SmallTests

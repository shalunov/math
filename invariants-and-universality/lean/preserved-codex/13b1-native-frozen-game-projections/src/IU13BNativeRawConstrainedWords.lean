import IU13BNativeOverwriteSupport
import IU13BNativeSupportCode
import IU13BNativePartialCantorBaireTape
import IU13BNativeRawNORSupport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F π i q T m n u v b₀ s : M.obj}

/-- Inspect only available raw bits and certificate symbols. A written
row address outside the cutoff is postponed, never guessed. -/
def ObservedGuard (M : ZFCModel.{0}) (π i m n u v b₀ k a b : M.obj) :=
  (∀ j, M.mem j k → M.mem j m → (¬∃ l, Address M π i l j) → (M.mem j u ↔ M.mem j a)) ∧
  (∀ l j, M.mem j k → M.mem l n → Address M π i l j → (M.mem l v ↔ M.mem j a)) ∧
  ∀ j x, M.mem j k → M.atPair b₀ j x → M.atPair b j x

def ConstrainedWord (M : ZFCModel.{0}) (π i q T m n u v b₀ l s : M.obj) :=
  ∀ k t a b, M.mem k M.omega → M.sub k l → M.Map t k M.omega → M.sub t s →
    PartialTape M q k t a b →
    M.atPair T (M.ordered k a) b ∧ ObservedGuard M π i m n u v b₀ k a b

def PassingWords (M : ZFCModel.{0}) (F π i q T m n u v b₀ Q : M.obj) :=
  ∀ s, M.mem s Q ↔ M.mem s F ∧ ∃ l, M.mem l M.omega ∧ M.Map s l M.omega ∧
    ConstrainedWord M π i q T m n u v b₀ l s

theorem exists_passingWords (M : ZFCModel.{0}) (F π i q T m n u v b₀ : M.obj) :
    ∃ Q, PassingWords M F π i q T m n u v b₀ Q := by
  let P := fun e : Nat → M.obj => ∃ l, M.mem l (e 10) ∧ M.Map (e 0) l (e 10) ∧
    ∀ k t a b, M.mem k (e 10) → M.sub k l → M.Map t k (e 10) → M.sub t (e 0) →
      (M.sub a k ∧ M.Map b k (e 10) ∧
        (∀ j, M.mem j k → (M.mem j a ↔ ∃ x, PairAt M (e 3) t j (e 11) x)) ∧
        ∀ j x, M.mem j k → M.atPair b j x →
          (∃ y, PairAt M (e 3) t j y x) ∨ (¬∃ y z, PairAt M (e 3) t j y z) ∧ x = e 12) →
      ((∃ h, h = M.ordered k a ∧ M.atPair (e 4) h b) ∧
        ObservedGuard M (e 1) (e 2) (e 5) (e 6) (e 7) (e 8) (e 9) k a b)
  obtain ⟨Q,h⟩ := M.cut F
    (push π (push i (push q (push T (push m (push n (push u (push v (push b₀
      (push M.omega (push M.one (M.env M.empty)))))))))))) P
    (by unfold P ObservedGuard Address PairAt; sets16410)
  refine ⟨Q,fun s => (h s).trans (and_congr_right (fun _ => ?_))⟩
  refine exists_congr (fun l => and_congr_right (fun _ => and_congr_right fun sm => ?_))
  unfold ConstrainedWord
  constructor
  · intro h k t a b kw kl tm ts p
    have gr (j x : M.obj) (hj : M.mem j k) (hx : M.atPair b j x) :
        (∃ y, PairAt M q t j y x) ∨ (¬∃ y z, PairAt M q t j y z) ∧ x = M.empty :=
      (map_at p.2.1 hx) ▸ p.2.2.2 _ hj
    obtain ⟨⟨l,rfl,e⟩,g⟩ := h _ _ _ _ kw kl tm ts ⟨p.1,p.2.1,p.2.2.1,gr⟩
    exact ⟨e,g⟩
  · intro h k t a b kw kl tm ts p
    have full : PartialTape M q k t a b :=
      ⟨p.1,p.2.1,p.2.2.1,fun j hj => p.2.2.2 _ _ hj (p.2.1.2 _ hj).2⟩
    obtain ⟨e,g⟩ := h _ _ _ _ kw kl tm ts full
    exact ⟨⟨_,rfl,e⟩,g⟩

theorem passingWords_prefix (words : words M F)
    {Q : M.obj} (h : PassingWords M F π i q T m n u v b₀ Q) : PrefixClosed M F Q := by
  intro a b af bq ab
  obtain ⟨_,l,lw,bm,good⟩ := (h _).mp bq
  obtain ⟨k,kw,am⟩ := (words _).mp af
  have kl : M.sub k l := fun j jk => (pair_domain bm (ab _ (am.2 _ jk).2)).1
  exact (h _).mpr ⟨af,k,kw,am,fun j s t r jw jk sm sa p =>
    good _ _ _ _ jw (fun x xj => kl _ (jk _ xj)) sm (fun x hs => ab _ (sa _ hs)) p⟩

end IU13B1.NativeProjection

import IU13BMountLosConstants
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

def Candidate (M : ZFCModel.{0}) (Q n D C i k y : M.obj) :=
  ∃ t, M.mem t D ∧ M.Map t n Q ∧ M.atPair t i y ∧
    ∀ j f x, j ≠ i → M.atPair C j f → M.atPair t j x → M.atPair f k x

theorem pick (M : ZFCModel.{0}) (Q κ n D C i : M.obj) (w : M.mem M.omega Q) :
    ∃ f, M.Map f κ Q ∧ ∀ k, M.mem k κ →
      (∃ y, M.mem y Q ∧ Candidate M Q n D C i k y) → Candidate M Q n D C i k (M.app f k) := by
  obtain ⟨R,r⟩ := M.relate κ Q (push Q (push n (push D (push C (M.env i)))))
    (fun s => (∃ y, M.mem y (s 2) ∧ Candidate M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) y) →
      Candidate M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by unfold Candidate; sets16410)
  change M.Rel κ Q R (fun k y =>
    (∃ x, M.mem x Q ∧ Candidate M Q n D C i k x) → Candidate M Q n D C i k y) at r
  exact select r (fun k _ => by
    by_cases v : ∃ x, M.mem x Q ∧ Candidate M Q n D C i k x
    · obtain ⟨x,xq,h⟩ := v
      exact ⟨_,xq,fun _ => h⟩
    exact ⟨_,w,fun h => (v h).elim⟩)

theorem resolve (c : Columns M Q κ n C) (hi : M.mem i n)
    (fq : M.mem f Q) (m : M.Map f κ Q)
    (w : ∀ k, M.mem k κ → (∃ y, M.mem y Q ∧ Candidate M Q n D C i k y) →
        Candidate M Q n D C i k (M.app f k)) :
    ∃ C', Columns M Q κ n C' ∧ Varies M n C C' i ∧
      ∀ k, M.mem k κ → ∀ t u, M.Map t n Q → M.Map u n Q →
        RowAt M C k t → RowAt M C' k u →
        (∃ v, M.mem v D ∧ column M n Q t v i) → M.mem u D := by
  obtain ⟨C',c',s,e⟩ := vary c hi fq m
  refine ⟨_,c',s,?_⟩
  rintro k ik t u mt mu x y ⟨v,vd,_,mv,h⟩
  have a : Candidate M Q n D C i k (M.app v i) := by
    refine ⟨v,vd,mv,(mv.2 _ hi).2,?_⟩
    intro j g z ne jg jz
    rw [←map_at mv jz,←h _ (pair_domain mv jz).1 ne]
    exact x _ _ _ jg (mt.2 _ (pair_domain mv jz).1).2
  obtain ⟨z,zd,mz,iz,b⟩ := w _ ik ⟨_,(mv.2 _ hi).1,a⟩
  have eq j (jn : M.mem j n) : M.app u j = M.app z j := by
    rw [(row c' ik mu).mp y j jn]
    by_cases p : j = i
    · subst j
      rw [e,map_at mz iz]
    rw [←s _ jn p]
    exact map_at (c.functions _ jn) (b _ _ _ p (c.family.2 _ jn).2 (mz.2 _ jn).2)
  have uz : u = z := by
    apply M.laws.ext
    intro l
    constructor
    · intro lu
      obtain ⟨j,jn,rfl⟩ := mu.1 _ lu
      rw [eq _ jn]
      exact (mz.2 _ jn).2
    intro lz
    obtain ⟨j,jn,rfl⟩ := mz.1 _ lz
    rw [←eq _ jn]
    exact (mu.2 _ jn).2
  exact uz.symm ▸ zd

theorem selects_from_closure (w : M.mem M.omega Q)
    (all : ∀ f, M.Map f κ Q → M.mem f Q) : Selects M Q κ := by
  intro n _ _ _ D _ i hi C c
  obtain ⟨f,m,l⟩ := pick M Q κ n D C i w
  exact resolve c hi (all _ m) m l
end Los
end IU13B1.Neeman

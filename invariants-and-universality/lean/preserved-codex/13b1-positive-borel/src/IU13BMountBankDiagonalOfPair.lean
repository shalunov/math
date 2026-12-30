import IU13BMountBankResolve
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


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

theorem project_right (l₀ : codes M n X A) (r₀ : codes M n Y B)
    (gen : ∀ H, Closed M n X Y A B H → M.atPair H D E) :
    M.sub D A ∧ M.sub E B ∧ ∀ H, Closed M n Y Y B B H → M.atPair H E E := by
  obtain ⟨H,h⟩ := M.cartesian (M.power A) (M.power B)
  obtain ⟨_,_,da,eb,u⟩ := (h _).mp (gen _ (full_product_is_closed l₀ r₀ h))
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) u
  refine ⟨(M.laws.power_spec _ _).mp da,(M.laws.power_spec _ _).mp eb,?_⟩
  intro J z
  obtain ⟨R,r⟩ := M.relate (M.power A) (M.power B) (M.env J)
    (fun v => M.atPair (v 2) (v 1) (v 1)) (by sets16410)
  change M.Rel (M.power A) (M.power B) R (fun _ e => M.atPair J e e) at r
  have entry d e : M.atPair R d e ↔ M.sub d A ∧ M.sub e B ∧ M.atPair J e e := by
    constructor
    · intro g
      obtain ⟨_,_,d',e',t⟩ := r.1 _ g
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) t
      exact ⟨(M.laws.power_spec _ _).mp d',(M.laws.power_spec _ _).mp e',(r.2 _ _ d' e').mp g⟩
    exact fun ⟨d,e,w⟩ => (r.2 _ _ ((M.laws.power_spec _ _).mpr d)
      ((M.laws.power_spec _ _).mpr e)).mpr w
  suffices p : Closed M n X Y A B R from ((entry _ _).mp (gen _ p)).2.2
  constructor
  · intro i j u v d e a
    apply (entry _ _).mpr
    rcases a with ⟨x,y⟩|⟨x,y⟩
    · exact ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,
        z.atoms _ _ u v _ _ (.inl ⟨y,y⟩)⟩
    exact ⟨fun _ m => ((x _).mp m).1,fun _ m => ((y _).mp m).1,
      z.atoms _ _ u v _ _ (.inr ⟨y,y⟩)⟩
  · intro d e de x y a c
    exact (entry _ _).mpr ⟨fun _ m => ((a _).mp m).1,fun _ m => ((c _).mp m).1,
      z.neg _ _ ((entry _ _).mp de).2.2 _ _ c c⟩
  · intro d e x y de xy f g a c
    obtain ⟨u,v,p⟩ := (entry _ _).mp de
    exact (entry _ _).mpr ⟨fun _ m => u _ ((a _).mp m).1,fun _ m => v _ ((c _).mp m).1,
      z.conj _ _ _ _ p ((entry _ _).mp xy).2.2 _ _ c c⟩
  intro i hi d e de x y a c
  exact (entry _ _).mpr ⟨fun _ m => (l₀ _).mpr ((a _).mp m).choose_spec.2.1,
    fun _ m => (r₀ _).mpr ((c _).mp m).choose_spec.2.1,
    z.some _ hi _ _ ((entry _ _).mp de).2.2 _ _ c c⟩

end Bank
end IU13B1.Neeman

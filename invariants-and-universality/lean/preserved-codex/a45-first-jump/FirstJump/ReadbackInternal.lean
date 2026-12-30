import FirstJump.CompactInternal

/-! Recovery of a random minimum from the selected family in the
first-order model. No representative is chosen as a function of R. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.AttainmentInternal FirstJump.CompactInternal FirstJump.SlackInternal
open FirstJump.RecoveryInternal
noncomputable section
namespace FirstJump.ReadbackInternal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500

/-- The two open tests on the successful secondary tapes. -/
def Rows (P : Real M → Real M → Prop) (a : N M) (Y : Real M) (l : N M)
    (t : Real M → Real M) (D : Row M) :=
  ∀ R u, P R u → ∃ V, ¬Cut true V (S (S b)) Y l ∧
    ∀ s, ¬OpenAt V 0 s → ∃ g A, Finite.Implements (join u s) a g ∧
      Enumerates g A ∧ ∀ n, OpenAt A n (t R) ∧
        ∀ d, Thin (fun z => OpenAt A n z ∧ ¬D n R s z) d

variable {J : Graph M} {G : Cuts M}

theorem readback (ad : AD M) (dj : InModel J) (cj : Compact J)
    (swap : SwapRandomness M) (dg : Defined G) (op : OpenCuts G) :
    ∃ B, ∀ x, TLe B x →
    (∀ r, ∃ z, Least (J x r) z ∧ MartinLof (join x r) z) →
    ∃ z L, Least (Merged J x x) z ∧ TLe L x ∧ TreeOf (Merged J x x) L ∧
      MartinLof x z ∧
      ∀ (F : Real M → M.obj) (y : Real M → Real M) (f E : Real M)
        (P : Real M → Real M → Prop) (a : N M) (Y : Real M) (l : N M)
        (t T : Real M → Real M) (D : Row M),
        RR.Internal.DegreeMap F → TLe x f →
        (∀ r, degree (y r) = degree (join x r)) →
        Small E → (∀ r, ¬AllOpen E r → F (join x r) = degree (join f r)) →
        PredicateInModel P → (∀ r, ∃ u, F (y r) = degree u ∧ P r u) →
        Rows (fun R u => Least (J x R) z ∧ P R u) a Y l t D → (∀ r v, Least (J x (join r v)) z → T r = t (join r v)) →
        MapD T → (∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h) →
        (∀ X k, ∃ tag, Covers G tag x z (Cyl X k) (Cyl Y l) D ∧ Separates G tag x z T) →
        (∃ p W, Computes (bit (join x f)) p ∧ Enumerates p W ∧ ∀ w, ¬OpenAt W 0 w ↔ w = z) ∧
        TLe z f := by
  obtain ⟨B,hB⟩ := select_and_read ad dj cj swap
  obtain ⟨K,hK⟩ := recover_trials ad dg op
  refine ⟨join B K,fun x above sections => ?_⟩
  obtain ⟨z,L,u,v,r,rand,g⟩ := hB x ((join_l _ _).trans above) sections
  refine ⟨z,L,u,v,r,rand,fun F y f E P a Y l t T D hF low eq small ae pred choice
    rows tr d ct cuts => ?_⟩
  obtain ⟨i,U,X,k,mass,good⟩ := g F y f E P costDepth hF eq small ae pred choice
  have inner : Inner f U Y i a l T D := by
    intro r s h
    obtain ⟨_,least,u,i,p⟩ := good (join r s) h
    obtain ⟨V,n,c⟩ := rows _ _ ⟨least,p⟩
    refine ⟨u,V,i,n,fun v b => ?_⟩
    rw [tr r s least]
    exact c v b
  obtain ⟨tag,cov,sep⟩ := cuts X k
  obtain ⟨c,s⟩ := hK x ((join_r _ _).trans above) f z U X Y i a l k tag T D
    d ct mass inner cov sep
  exact ⟨c,s.trans (join_le low (TLe.refl _))⟩

end FirstJump.ReadbackInternal

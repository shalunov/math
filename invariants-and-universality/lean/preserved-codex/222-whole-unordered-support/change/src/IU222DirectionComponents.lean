import IU222LabelDecision
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M}

theorem no_extra (ad : AD M) (o : Obstruction x n G C E)
    (h : FixedIndex G E n b d T) (u : AE M (HitsAll T n k))
    (w : ¬Achieved G E n b d (S k)) :
    AE M (fun r => ∀ i, i < n → T i r < k) := by
  let P := fun i r => k ≤ T i r
  have p : FixedFace G E n b d P := by
    refine ⟨fun i r => (Num.const _).le (h.1 i r),?_,?_⟩
    · intro r i y v m a
      unfold P
      rw [h.2.1 _ _ y v m a]
    intro r i y v p q g f j
    dsimp only [P]
    rw [h.2.2 _ _ y v p q g f j]
  rcases face_law ad o p with l|l
  · exact (no_extend ad h u w p l (ae_all fun _ _ _ e y => (nlt e y).elim)).elim
  exact l.imp fun _ e i y => (split_lt _ _).resolve_right (fun g => e ⟨i,y,g⟩)

structure Components (G : M.obj) (E : Real M) (n b d k : N M)
    (T : N M → Real M → N M) : Prop where
  positive : 0 < k
  bound : k ≤ n
  stable : FixedIndex G E n b d T
  full : AE M (fun r => HitsAll T n k r ∧ ∀ i, i < n → T i r < k)
  decides : ∀ F, InvariantEvent G E n b d F → ∃ H, LocalPred M H ∧
    AE M (fun r => ∀ i, i < n → ∀ s, Nonzero d s → (F r i (Cyl s d) ↔ H (T i r)))

theorem components (ad : AD M) (o : Obstruction x n G C E) (b : N M)
    (l : pow (S n) < pow d) : ∃ k T, Components G E n b d k T := by
  obtain ⟨k,T,h,y,w⟩ := maximal_index ad G E n b d
  have t := y.both (no_extra ad o h y w)
  obtain ⟨r,c,a⟩ := t.choose
  refine ⟨k,T,llt (zle _) (a 0 o.positive),hits_bound h.1 c,h,t,?_⟩
  intro F f
  obtain ⟨H,v,g⟩ := classifies ad o h y w (fixed_project f)
  refine ⟨H,v,?_⟩
  apply (g.both (direction_free ad o f l)).imp
  intro r q i u s e
  apply Iff.trans _ (q.1 i u)
  exact ⟨fun j t p => (q.2 s t e p i u).mp j,fun j => j s e⟩

end Directions
end IU222FO.Decode

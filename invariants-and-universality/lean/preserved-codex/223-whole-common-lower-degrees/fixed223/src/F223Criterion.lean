import F223Cuts
import F223Result
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

def PositivePiece (G : M.obj) (P : Real M → Prop) :=
  Region M P ∧ ¬AE M (fun r => ¬P r) ∧ ∀ r s, P r → P s → Root G r = Root G s → r = s

theorem positive_piece_of_eventual (ad : AD M) (h : Eventual G 1) :
    ∃ P, PositivePiece G P := by
  obtain ⟨T,D,t,d,e⟩ := h
  let Z := fun i r => Revealed G 1 T D r ∧ ticket G T D 0 r = i
  have p : ChoiceDef M Z := fun i r => (revealedD G 1 t d r).and
    ((ticketD G t d (Num.const _) r).eq i)
  have u : ∃ i, ¬AE M (fun r => ¬Z i r) := by
    apply byContradiction
    intro no
    obtain ⟨r,a,b⟩ := (e.both (all_indices ad p
      (fun i => byContradiction fun k => no ⟨i,k⟩))).choose
    exact b ⟨_,a,rfl⟩
  obtain ⟨i,g⟩ := u
  refine ⟨Z i,fun r => p (Num.const i) r,g,fun r s a b eq => ?_⟩
  apply ticket_injective t d (a.1 _ (next _)) (b.1 _ (next _))
  change join (Root G r) (tag (ticket G T D 0 r)) = join (Root G s) (tag (ticket G T D 0 s))
  rw [eq,a.2,b.2]

theorem event_iff_bounded (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (z : Real M) :
    Eventual G 1 ↔
      ∃ P, Region M P ∧ ¬AE M (fun r => ¬P r) ∧ BoundedFibers G z P := by
  constructor
  · intro h
    obtain ⟨P,p,t,f⟩ := positive_piece_of_eventual ad h
    exact ⟨P,p,t,fun r a s b e => (f r s a b e).symm ▸ join_r z s⟩
  exact fun ⟨_,d,p,k⟩ => bounded_predicts ad o d p k

theorem event_iff_compact (ad : AD M) (o : Obstruction x 1 G C₀ E₀) :
    Eventual G 1 ↔ ∃ W : Real M, PositivePiece G (fun r => ¬OpenAt W 0 r) ∧
      (∀ r, ¬OpenAt W 0 r → ¬AllOpen E₀ r) ∧
      ∀ i b, StableOn W (fun r => bit (Root G r) i = b) := by
  constructor
  · intro h
    obtain ⟨P,p,t,f⟩ := positive_piece_of_eventual ad h
    let R := fun r => P r ∧ ¬AllOpen E₀ r
    have d : Region M R := fun r => (p r).and (allOpenD (RV.const _) r).neg
    have b : ¬Vanishes R := fun v => t
      ((((null_iff ad d).mpr v).both (outside_small ad o.small)).imp
        (fun _ y w => y.1 ⟨w,y.2⟩))
    obtain ⟨k,l⟩ := not_forall.mp b
    obtain ⟨W,u,g,v,_⟩ := stable_core ad d (rootD G)
      (J:=fun _ => 0) (fun _ => Num.const _) (S k)
    have a : Region M (fun r => ¬OpenAt W 0 r) := fun r => (openR W 0 r).neg
    refine ⟨W,⟨a,?_,fun r s j i => f _ _ (g r j).1 (g s i).1⟩,fun r j => (g r j).2,v⟩
    intro bad
    exact l ((u.either ((null_iff ad a).mp bad (S k))).sub
      (fun r y => (em (OpenAt W 0 r)).elim (fun e => .inl ⟨y,e⟩) Or.inr))
  rintro ⟨W,⟨_,p,f⟩,u,v⟩
  exact compact_predicts (z₀:=x) ad o v u p
    (fun r a s b e => (f r s a b e).symm ▸ join_r x s)

/-- A direct consequence on the original base. If the actual observed
degree graph is bounded-to-one even on a positive event, its
non-recovery would force concrete finite incidence violations. -/
theorem charged_or_cuts (ad : AD M) (f : isMap M Y) (u : DiffuseLaw Y x)
    (z : Real M) (d : Region M P) (p : ¬AE M (fun r => ¬P r))
    (a : ∀ r s, P r → P s → Project.value Y x r = Project.value Y x s → TLe r (join z s)) :
    charged Y x (degree x) ∨ ∀ j : N M, ¬CutBound j := by
  apply or_iff_not_imp_left.mpr
  intro n
  obtain ⟨G,C,E,o,g⟩ := anchor ad f u n
  let R := fun r => P r ∧ ¬AllOpen E r
  have rd : Region M R := fun r => (d r).and (allOpenD (RV.const _) r).neg
  have rp : ¬AE M (fun r => ¬R r) :=
    fun v => p ((v.both (outside_small ad o.small)).imp (fun _ h y => h.1 ⟨y,h.2⟩))
  have b : BoundedFibers G z R := by
    intro r i s j e
    have q := g _ _ (good_value o.borel i.2)
    have t := g _ _ (good_value o.borel j.2)
    exact a _ _ i.1 j.1 (q.1.symm.trans ((congrArg degree e).trans t.1))
  exact fun _ => cut_forbidden ad o (bounded_predicts ad o rd rp b)

end IU223FO.Fixed

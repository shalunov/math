import MartinLR.SplitMark
import MartinLR.Accuracy
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open FirstJump.Internal (AboveJump Shared Cofinal cone_cofinal)
open Signed Distribution
open FirstJump.Coding.Internal (Majorant clock v)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {E A₀ : Real M} {β Δ u : Real M → Real M} {v₀ : Full K}
open Tables (Accurate Library catalog)

/-- At a joined input, the cut order and the sample tape may be kept as
part of the witness. No function choosing either is used. -/
def Reported (F : Real M → M.obj) (K x : Real M) :=
  ∃ w r m A P j D z, ∃ B : Weighted.Catalog w,
    x = join w r ∧ F w = degree A ∧ F x = degree (join A r) ∧ TLe K w ∧
    Marks.RandomMark x (sumOrd (natural M) (bits K)) (join (first m) (rest m)) ∧
    degree (join x (first m)) = degree (jump x) ∧
    MartinLof (join x (first m)) D ∧ TLe D (join A r) ∧
    MarkedWitness F (onePlus K) w A m P B j r D z ∧ Transcript K w r m D z B

theorem report (k : Full K) (l : TLe K w) (a : TLe (MartinLR.Grid.Schedule.Cut.table K) w)
    (t : F w = degree A₀) {B : Weighted.Catalog w}
    (p : MarkedWitness F (onePlus K) w A₀ m P B j r y z) :
    Reported F K (join w r) := by
  have h := jump_row k (l.trans (join_l _ _)) p.suffix
  exact ⟨w,r,m,A₀,P,j,y,z,B,rfl,t,p.input.selected.adjoining,l,split_mark k p.suffix,h,
    random_down ((degree_eq _ _).mp h).1 p.input.random,p.input.below,p,transcript k l a p⟩

def Missing (Δ : Real M → Real M) (f : Fn M) (w m : Real M) (e : N M) :=
  ∀ D Q, Computes (bit w) D → Computes (bit w) Q → ¬Accurate Δ f D Q w m e

/-- The failure of every computable pair of numerical rates is on one
and the same random mark. The sample piece is positive and common to
all catalogs, including the ones built by Tables.catalog. -/
def Unresolved (F : Real M → M.obj) {K : Real M} (k : Full K)
    (β Δ : Real M → Real M) (i : N M) (w : Real M) :=
  let f := Signed.schedule (orderGrid Δ)
  let e := lo (hi (lo i))
  Library Δ f w ∧ Recovery.Reader w (v f w) ∧
  (∀ r, degree (join w r) = degree (v f w r)) ∧
  ∀ A, F w = degree A → ∃ m P j q b,
    Recovery.MarkAt (suffixOrder (first_full k)).Lex w m ∧
    ¬Thin (fun t => ¬OpenAt P 0 t) b ∧ Missing Δ f w m e ∧
    ∀ B : Weighted.Catalog w, B.count = orderLimit →
      Weighted.Piece P w A B j q (W β Δ f w m e) ∧
      (∀ d, ∃ l, ∀ n, n < d → ∀ r, Stable β Δ f w m P e n l r) ∧
      ¬Comparison Δ f B m e

theorem unresolved (ad : AD M) (dc : DC M) (d : DegreeMap F) (g : OnCone (Raises F))
    (p : OnCone (Preserves F)) (a : Data F (first_full v₀) E i u β Δ)
    (q : ¬Cofinal (Reported F K)) : OnCone (Unresolved F v₀ β Δ i) := by
  have c := clock (order_majorant ad a).internal
  obtain ⟨b,l⟩ := placed ad dc d g p a
  obtain ⟨b',l'⟩ := Tables.library_cone a c
  obtain ⟨b'',l''⟩ := not_cofinal_iff.mp q
  refine ⟨join (join K (MartinLR.Grid.Schedule.Cut.table K)) (join b (join b' b'')),fun w t => ?_⟩
  have r := (join_l _ _).trans t
  have s := (join_r _ _).trans t
  have y := (join_r _ _).trans s
  obtain ⟨u₁,u₂,u₃⟩ := l _ ((join_l _ _).trans s)
  have h := l' _ ((join_l _ _).trans y)
  refine ⟨h,u₁,u₂,fun A p₀ => ?_⟩
  obtain ⟨m,P,j,v,b₀,R,T,L⟩ := u₃ _ p₀
  have no (B : Weighted.Catalog w) (o : B.count = orderLimit) :
      ¬Comparison Δ (Signed.schedule (orderGrid Δ)) B m (lo (hi (lo i))) := by
    intro z
    obtain ⟨r₀,D,z₀,Z⟩ := (L B o).2.2 z
    exact l'' (join w r₀) (((join_r _ _).trans y).trans (join_l _ _))
      (report v₀ ((join_l _ _).trans r) ((join_r _ _).trans r) p₀ Z)
  refine ⟨m,P,j,v,b₀,R,T,fun D Q u v z => ?_,fun B o => ⟨(L B o).1,(L B o).2.1,no B o⟩⟩
  exact no (catalog h u v _) (Tables.catalog_count _ _ _ _) (Tables.comparison a c h u v z)

end MartinLR.Replay

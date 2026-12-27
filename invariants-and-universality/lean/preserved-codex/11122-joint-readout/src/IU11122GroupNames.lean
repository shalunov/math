import IU11122SignedReadout

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

open IU16410.CohenRealization.BinaryNames (childBound)

theorem collect_graph {R : GroundRelation V} (defR : InternallyCodedRelation V R)
    (env : Nat → V.obj) (total : ∀ u, V.mem u X → ∃ y, R env u y) :
    ∃ Y F, V.Map F X Y ∧ ∀ u, V.mem u X → R env u (V.app F u) := by
  obtain ⟨Y,hY⟩ := ground_internal_witness_bound (ground_transitive_cover V) defR env X
  obtain ⟨w,hw⟩ := V.relate X Y env (fun t => R (fun n => t (n+2)) (t 0) (t 1))
    (defR (fun n => n+5) 0 1)
  exact ⟨Y,select hw (fun u hu => hY u hu (total u hu))⟩

def SubRule (V : ZFCModel.{0}) (φ : Formula) (E a τ β σ : V.obj) :=
  ∀ u p, V.atPair σ u p ↔ IU11121.Extension.Reads V E p u a ∧
    Interpret V E (push u (push τ (V.env β))) φ p

theorem dSubRule (V : ZFCModel.{0}) (φ : Formula) (E a τ β σ : Nat) :
    V.D (fun s => SubRule V φ (s E) (s a) (s τ) (s β) (s σ)) := by
  unfold SubRule
  apply D.every
  apply D.every
  apply D.iff (D.atPair V (σ+2) 1 0)
  apply D.both (IU11121.Extension.dReads V (E+2) 0 1 (a+2))
  refine (dInterpret V φ (E+2) 0 (push 1 (push (τ+2) (fun _ => β+2)))).congr ?_
  intro s
  have eq : (fun i => s (push 1 (push (τ+2) (fun _ => β+2)) i)) =
      push (s 1) (push (s (τ+2)) (V.env (s (β+2)))) := by
    funext i
    match i with
    | 0 | 1 | _+2 => rfl
  rw [eq]

variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem subRule_iff {φ : Formula} :
    SubRule V φ P.edges a τ b σ ↔ FixedSub R a σ φ (push τ (V.env b)) := by
  refine forall_congr' fun u => forall_congr' fun p => iff_congr Iff.rfl ?_
  apply (and_congr (reads_iff P) Iff.rfl).trans
  apply and_congr_right
  intro h
  obtain ⟨t,ht,_⟩ := h
  exact interpret_iff P φ _ ht.1

theorem name_map (mf : V.Map f X Y) (φ : Formula) (a b T : V.obj)
    (ht : V.Product (childBound V a) P.carrier T) :
    ∃ g, V.Map g X (V.power T) ∧ ∀ z, V.mem z X →
      FixedSub R a (V.app g z) φ (push (V.app f z) (V.env b)) := by
  obtain ⟨r,hr⟩ := V.relate X (V.power T) (push P.edges (push a (push b (V.env f))))
    (fun s => ∃ i, V.atPair (s 5) (s 0) i ∧ SubRule V φ (s 2) (s 3) i (s 4) (s 1))
    (by apply D.some; exact (D.atPair V 9 1 0).both (dSubRule V φ 6 7 0 8 2))
  obtain ⟨g,mg,hg⟩ := select hr (by
    intro z hz
    obtain ⟨σ,m,h⟩ := subset_code P _ _ ht φ (push (V.app f z) (V.env b))
    exact ⟨σ,m,_,(mf.2 _ hz).2,(subRule_iff P).mpr h⟩)
  refine ⟨g,mg,fun z hz => ?_⟩
  obtain ⟨i,fi,c⟩ := hg _ hz
  have eq : V.app f z = i := map_at mf fi
  rw [eq]
  exact (subRule_iff P).mp c

theorem normalize_map (mf : V.Map f X Y) :
    ∃ W g, V.Map g X W ∧ ∀ z, V.mem z X → NormalName P (V.app f z) (V.app g z) := by
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨B,hB⟩ := make_thresholds V
  obtain ⟨a,ha⟩ := labels_total V P.carrier Q
  obtain ⟨β,hβ⟩ := labels_total V P.carrier B
  obtain ⟨T,hT⟩ := V.cartesian (childBound V a) P.carrier
  obtain ⟨g,mg,hg⟩ := name_map P mf liftFormula a β T hT
  exact ⟨_,g,mg,fun z hz => ⟨Q,B,a,β,T,hQ,hB,ha,hβ,hT,(mg.2 _ hz).1,hg _ hz⟩⟩

end
end IU11122

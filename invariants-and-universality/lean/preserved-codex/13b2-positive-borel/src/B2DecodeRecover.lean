import B2DecodeLift
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



theorem subtreeRoster.extends (p : subtreeRoster V A I K E W) (q : subtreeRoster V A I K E L) :
    V.sub W L := by
  intro z m
  obtain ⟨f,i,rfl,a,b⟩ := p.1 _ m
  exact (q.2 _ a _ b).mpr ((p.2 _ a _ b).mp m)

theorem stageRecord.recovers (p : stageRecord V X A I K E F) (t : V.isTrans B)
    (u : subtreeQuotient V A B f I K E F W q) :
    V.mem W X ∧ V.mem B X ∧ V.mem q X := by
  obtain ⟨W',z,l,R,_,r,D,_,B',b,q',w,d⟩ := p
  have eq := V.laws.ext _ _ (fun i =>
    Iff.intro (l.extends u.classes i) (u.classes.extends l i))
  subst W'
  have c : ordinalCode V W R B q :=
    ⟨u.map,u.onto,r.1,fun i j m n => (r.2 _ _ m n).trans (u.rule n m)⟩
  obtain ⟨_,rfl,rfl⟩ := d.restore c t
  exact ⟨z,b,w⟩

theorem stagePreparation.records (s₃ : stagePreparation V L I J U F α β P A T f π R D Q i)
    (h : Inaccessible V κ) (v : levels V κ H)
    (x : V.app L V.empty = V.app H κ) (w : Inaccessible V β)
    (nw : V.mem n V.omega) (j₀ : StageArrow V J V.empty n j) :
    stageRecords V (V.app D n) (V.app j (V.app H β)) := by
  have r := s₃.collapsed
  have d := r.copy.placed.tree
  have t := V.laws.infinity.1.1
  have e := d.diagram.admissible _ _ _ t nw (d.root _ nw) j₀
  have u := r.rootHeight.1
  have b := stageLevel.root h v w.1.1 (x ▸ u)
  have y : V.mem (V.app H β) (V.app L V.empty) := by rw [x]; exact column_level v b
  have z : recordHeight V (V.app L V.empty) β (V.app H β) := by
    rw [x]
    exact recordHeight.rank h v b w
  have l := (recordHeight.shift e (d.diagram.ranks _ t) (d.diagram.ranks _ nw) u y).mp z
  have k := r.original.1.2.1 _ nw
  have a := s₃.full.2 _ nw
  exact l _ k.1 k.2 ((r.original.2 _ nw).2 _ j₀) _ a.1 a.2.1

end IU13B2.Dyadic.InternalTree.Loom

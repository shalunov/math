import B2OwnIndexTotal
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


theorem markedCut.ordinary (m : markedCut V B X i) :
    ∃ A Y, relativeLast V (sharpMarkedDefBase V A) i Y ∧
      classElementary V.mem (fun x => V.mem x Y) (fun x => V.mem x X) := by
  obtain ⟨A,Y,_,f,sub,l⟩ := m
  refine ⟨A,Y,f,sub,?_⟩
  intro s w φ
  obtain ⟨t,a⟩ := markedFrame.exists_table V Y A
  obtain ⟨u,b⟩ := markedFrame.exists_table V X B
  obtain ⟨c,q⟩ := sharp_actual_em_uniform_ordinary_row V 0 φ
  obtain ⟨y,r⟩ := q A Y t.C t.E t.S ⟨t,_,a.1.choose_spec,a.2,rfl,rfl,rfl⟩
  obtain ⟨x,j⟩ := q B X u.C u.E u.S ⟨u,_,b.1.choose_spec,b.2,rfl,rfl,rfl⟩
  obtain ⟨n,d⟩ := sharp_actual_em_formula_slots V φ
  obtain ⟨g,z,p⟩ := sharp_actual_em_fill_slots n s w
  exact (d Y (sharpExternalEnv V g) s p).symm.trans ((r _ z).symm.trans
    ((l t u a b c y x g z).trans ((j _ (sharp_em_map_widen z sub)).trans
      (d X (sharpExternalEnv V g) s p))))

def shiftClosed (V : ZFCModel.{0}) (j : V.obj) :=
  ∀ i, V.mem i j → ∀ a, V.mem a j → ∃ y, V.mem y j ∧ ∃ f, shiftGraph V i a y f

theorem markTower.closed (h : markTower V κ B F X) (d : V.mem j κ) (m : markedCut V B X j) :
    shiftClosed V j := by
  obtain ⟨A,Y,v,k⟩ := m.ordinary
  have o := ord_mem h.regular.1.1 d
  have tr := sharp_marked_stage_transitive o v
  have ord := sharp_marked_stage_ordinals o v.choose_spec.1 _ v.choose_spec.2
  intro i r a u
  have iy := (ord _ (ord_mem o r)).mpr r
  have ay := (ord _ (ord_mem o u)).mpr u
  have t : relativeTicket V (fun U s => shiftHit V U (s 0) (s 1)) := by
    unfold shiftHit
    apply relativeTicket.some
    apply relativeTicket.some
    apply shiftGraph.ticket
  obtain ⟨φ,p⟩ := t
  let s := push i (fun _ => a)
  have w : ∀ n, V.mem (s n) Y := by rintro (_|n); exact iy; exact ay
  obtain ⟨y,b,c,f,e,g⟩ := h.total (h.regular.1.1.1 _ d _ r) _ (h.regular.1.1.1 _ d _ u)
  have l := ((p Y tr s w).symm.trans ((k.2 s w φ).trans
    (p X h.trans s (fun n => k.1 _ (w n))))).mpr ⟨y,b,f,e,g⟩
  obtain ⟨y',b',_,_,g'⟩ := l
  obtain rfl := g.unique g' (ord_mem o u)
  exact ⟨y,(ord _ c).mp b',f,g⟩

end IU13B2.Dyadic.InternalTree.Loom

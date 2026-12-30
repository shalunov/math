import B2CompactRanks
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


/-- Generalize the restoration argument of B2RivalRestore from a
    prescribed +3 level to any level strictly above the mark. -/
theorem replyReads.atHeight (p : playBase G δ (V.ordered X f) τ W A) (l : Inaccessible V δ)
    (s : levels V δ L) (n : V.mem ν δ) (q : V.mem τ β) (ot : V.Ordinal η) (ub : V.mem β η)
    (u : levels V η H) (b : U = V.app H η)
    (fr : sharpEMTicketFrame V V.empty U G.C E D)
    (r : replyReads G L δ (V.ordered X f) ν β U D N)
    (cells : ∀ c z, V.atPair N c z → V.mem c G.C ∧ V.Map z V.omega (V.app L ν)) :
    rankFragment V V.omega V.empty δ L G.C (V.app W τ) A X f ν N β η := by
  obtain ⟨T,t⟩ := V.relate G.C A (push V.omega (push V.empty (push U (push D (V.env β)))))
    (fun s => playTrial V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by unfold playTrial; sets16410)
  change V.Rel G.C A T (playTrial V V.omega V.empty U D β) at t
  have ut := ot.1 _ ub _ q
  have sub : V.sub (V.app W τ) U := by
    rw [b,← u.agree p.stages ot (below_top ut) (at_top _ _)]
    exact u.mono ot (at_top _ _) ut
  have by₀ : V.mem β U := by rw [b]; exact u.ordinals ot (at_top _ _) _ ub
  have row : playRow V G.C A (V.app W τ) β η U D T :=
    ⟨ot,⟨H,u,b⟩,sub,by₀,⟨E,fr⟩,t.2⟩
  obtain ⟨Y,h,exp⟩ := p.expose l s row
  obtain ⟨N',_,clip⟩ := h.clip n (V.app W τ) T
  have rr := exp _ _ n clip
  apply row.fragment s n
  intro c z
  rw [← clip]
  by_cases valid : V.mem c G.C ∧ V.Map z V.omega (V.app L ν)
  · obtain ⟨cc,zm⟩ := valid
    obtain ⟨a,b₁,y,g,am,bm,ym,i₁,i₂,i₃,gm,i₄,p₁⟩ := r _ _ cc zm
    obtain ⟨a',b',y',g',am',bm',ym',j₁,j₂,j₃,gm',j₄,p₂⟩ := rr _ _ cc zm
    have z' : V.Map z V.omega U :=
      ⟨zm.1,fun _ t => ⟨h.contains _ (s.mono l.1.1 (at_top _ _) n _ (zm.2 _ t).1),(zm.2 _ t).2⟩⟩
    obtain rfl := sharp_assignment_push_unique z' am am' i₁ j₁
    obtain rfl := sharp_assignment_push_unique am bm bm' i₂ j₂
    obtain rfl := sharp_assignment_push_unique bm ym ym' i₃ j₃
    obtain rfl := sharp_assignment_push_unique ym gm gm' i₄ j₄
    exact p₁.trans p₂.symm
  exact iff_of_false (fun w => valid (cells _ _ w)) (fun w =>
    valid ⟨((clip _ _).mp w).1,((clip _ _).mp w).2.1⟩)

end IU13B2.Dyadic.InternalTree.Loom

import B2RivalRecursion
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

theorem savedRows.agree (h : savedRows G U E T)
    (a : ∀ c f, V.mem c G.C → V.Map f V.omega U →
      (V.atPair R c f ↔ sharpEMClause G U V.empty R c f))
    (cc : V.mem c G.C) (fe : V.mem f E) :
    V.atPair T c f ↔ V.atPair R c f := by
  obtain ⟨B,b⟩ := V.cut V.omega
    (push G.C (push G.K (push E (push T (V.env R)))))
    (fun s => ∃ c f, V.mem c (s 1) ∧ V.atPair (s 2) c (s 0) ∧ V.mem f (s 3) ∧
      ¬ (V.atPair (s 4) c f ↔ V.atPair (s 5) c f)) (by sets16410)
  change ∀ n, V.mem n B ↔ V.mem n V.omega ∧
    ∃ c f, V.mem c G.C ∧ V.atPair G.K c n ∧ V.mem f E ∧
      ¬ (V.atPair T c f ↔ V.atPair R c f) at b
  by_contra bad
  obtain ⟨n,v,m⟩ := V.laws.foundation _ (nonempty_set ((b _).mpr
    ⟨(G.rank.2 _ cc).1,c,f,cc,(G.rank.2 _ cc).2,fe,bad⟩))
  obtain ⟨_,c₀,g,k,r,d,dis⟩ := (b _).mp v
  obtain rfl := map_at G.rank r
  have same (i) (ci : V.mem i G.C)
      (lt : V.atPair G.Fl c₀ i ∨ V.atPair G.Fr c₀ i ∨ V.atPair G.Bdy c₀ i)
      (x) (hx : V.mem x E) : V.atPair T i x ↔ V.atPair R i x := by
    by_contra no
    exact m _ (G.decrease _ _ k ci lt) ((b _).mpr
      ⟨(G.rank.2 _ ci).1,i,x,ci,(G.rank.2 _ ci).2,hx,no⟩)
  have u := h.1 _ d
  apply dis
  rw [h.2 _ k _ d,a _ _ k u.1,← rowClause.read u.1 (fun _ q => (h.1 _ q).1) u.2]
  unfold rowClause
  refine or_congr Iff.rfl (or_congr ?_ (and_congr_right fun _ => ?_))
  · exact exists_congr fun i => and_congr_right fun ci =>
      exists_congr fun j => and_congr_right fun cj =>
      and_congr_right fun l => and_congr_right fun r =>
      imp_congr (same _ ci (.inl l) _ d) (same _ cj (.inr (.inl r)) _ d)
  exact forall_congr' fun i => imp_congr_right fun ci => imp_congr_right fun r =>
    forall_congr' fun x => imp_congr_right fun _ => exists_congr fun y => and_congr_right fun t =>
    and_congr_right fun _ => same _ ci (.inr (.inr r)) _ t

theorem savedRows.ofFull
    (env : ∀ b, V.mem b E ↔ V.Map b V.omega U)
    (a : ∀ c f, V.mem c G.C → V.Map f V.omega U →
      (V.atPair R c f ↔ sharpEMClause G U V.empty R c f)) :
    savedRows G U E R := by
  have p (f) (h : V.mem f E) (x) (m : V.mem x U) :
      ∃ b, V.mem b E ∧ rowPush V V.omega V.empty U f b x := by
    obtain ⟨b,e,z⟩ := sharp_assignment_push_exists m ((env _).mp h)
    exact ⟨_,(env _).mpr e,(rowPush.read ((env _).mp h)).mpr z⟩
  exact ⟨fun _ h => ⟨(env _).mp h,p _ h⟩,fun _ cc _ e =>
    (a _ _ cc ((env _).mp e)).trans (rowClause.read ((env _).mp e)
      (fun _ r => (env _).mp r) (p _ e)).symm⟩


end IU13B2.Dyadic.InternalTree.Loom

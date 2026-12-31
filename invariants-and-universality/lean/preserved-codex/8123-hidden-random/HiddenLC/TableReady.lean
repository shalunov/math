import HiddenLC.FiniteRanges
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace HiddenLC.Internal
open CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}
open Listing.Path (atTime timeD)
open FirstJump.Prescribed.Internal (OneGeneric)
open Representation (indexed)
open Reading Listing.Lottery Listing.Lottery.Shift
variable {P₁ Q₁ : Real M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}
variable {L₀ : Series M} {u' v z t h l r : N M}

/-- The lottery hits every target, allowing its witnesses in the last
cylinder to depend on the target and on the first input. -/
theorem point_later (l : FinitePaint p q)
    (c : ∀ i B, OpenCode e i B ↔ Covers q i B)
    (f : Inside a) (v : Lists (Level (width j t)) (pow (width j t)) a)
    (b : Wide p B (look t 1)) (r : N M) :
    Later (colorSeries (width j t) f) j t e r B := by
  let h := width j t
  let L := colorSeries h f
  obtain ⟨d,z⟩ := b (trials r h)
  refine ⟨d,fun k y => ?_⟩
  obtain ⟨T,u,inj⟩ := z k y
  let g := canon (slots k) (pow h)
  let x := look T
  have o : Inside x := look_in _
  have y₀ := miss_any (r:=r) g o (fun i t => slot_bound (u i t).1) inj
  have l₀ : LocalPred M (fun s => ∃ i, i < pow h ∧ Avoids g x (trials r h) i s) := by
    intro Γ C I u
    apply D.exN
    let i := Num.norm (V.last C)
    exact (i.lt (Num.const _)).and (avoidsD g o _ i u.up)
  apply y₀.sub l₀ (loses_pred L j t k e B)
  intro s _ no
  apply byContradiction
  intro bad
  apply no
  apply (c _ _).mpr
  intro w bw
  simp only [Series.args,lo_cp,hi_cp] at bw ⊢
  obtain ⟨i,hi,di⟩ := (v.2 w).mp bw
  obtain ⟨v₀,n⟩ := not_forall.mp (show ¬Avoids g x (trials r h) i s from fun a => bad ⟨i,hi,a⟩)
  obtain ⟨t₀,u₀⟩ := Classical.not_imp.mp n
  have a₀ := not_not.mp u₀
  obtain ⟨lev,G,y,m⟩ := u v₀ t₀
  refine ⟨G,y,(l _ _ _ _ _).mpr ⟨x v₀,⟨?_,m⟩,?_⟩⟩
  · rw [(color_spec f h k s).1];exact lev
  rw [(color_spec f h k s).2 _ lev]
  exact (congrArg a a₀).trans di

theorem table_ready (ad : AD M) (l : FinitePaint p q)
    (c : ∀ i B, Hits s (graph B) i ↔ Covers q i B)
    (b : bit W 0 = 1) (j t : N M) (d : Region M P₁)
    (y : Relative99 P₁ (look t 0))
    (f : ∀ P, P₁ P → Wide p (join A P) (look t 1)) :
    ∃ v, Accepted W 1 s (cp (cp j v) t) A := by
  obtain ⟨i,endp,g⟩ := compile_gates W 1 s
  obtain ⟨a,z⟩ := level_count (width j t)
  let L := colorSeries (width j t) (fnVal M a)
  have p₀ (P) (h : P₁ P) : Later L j t (look i 1) (plus (three M) 1) (join A P) :=
    point_later l (fun _ _ => (endp _ _).trans (c _ _)) (fnVal _ _) z (f P h) _
  obtain ⟨m,r⟩ := gate_fair ad (g 0 (next _)) b d y p₀
  obtain ⟨k,_,u⟩ := (r m (refl _)).some (L.nonempty _) (loses_pred _ _ _ _ _ _)
  obtain ⟨H,h,v⟩ := section_exists endp g (L.args j t m k)
  exact ⟨_,H,h,(v _ _).mpr (not_not.mp u)⟩

theorem accepted_hits (b : bit W 0 = 1)
    (t : Accepted W 1 p (cp (cp j v) z) A) (h : Relative99 P₁ (look z 0)) :
    ∃ P, P₁ P ∧ Hits p (graph (join A P)) (cp (cp j v) z) := by
  obtain ⟨T,g,a⟩ := t
  have y := ((g.2 0 (next _) A).mp a).1 b
  rw [hi_cp] at y
  obtain ⟨P,r,q⟩ := y.meets h.many
  exact ⟨P,q,(g.1 _).mp r⟩


end HiddenLC.Internal

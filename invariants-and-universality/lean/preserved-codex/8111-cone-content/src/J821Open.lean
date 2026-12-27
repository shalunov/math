import J821Batches
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def Overt (P : Real M → Prop) :=
  ∀ a, P a → ∃ n, ∀ b, Agree a b n → P b
variable {P Q : Real M → Prop} {U V : Real M} {j k : N M}
theorem openR (U : Real M) (j : N M) : Region M (OpenAt U j) :=
  fun a => openD (RV.const _) (Num.const _) a
theorem openO (U : Real M) (j : N M) : Overt (OpenAt U j) :=
  fun _ ⟨w,e,c⟩ => ⟨lo w,fun _ h => ⟨w,e,c.transfer h⟩⟩
theorem Overt.both (p : Overt P) (q : Overt Q) : Overt (fun a => P a ∧ Q a) := by
  rintro a ⟨v,w⟩
  obtain ⟨m,d⟩ := p a v
  obtain ⟨n,e⟩ := q a w
  exact ⟨plus m n,fun b r => ⟨d _ (r.mono (leP _ _)),e _ (r.mono (leQ _ _))⟩⟩
theorem Overt.either (p : Overt P) (q : Overt Q) : Overt (fun a => P a ∨ Q a) := by
  rintro a (v|w)
  · obtain ⟨n,d⟩ := p a v
    exact ⟨n,fun b h => .inl (d b h)⟩
  obtain ⟨n,d⟩ := q a w
  exact ⟨n,fun b h => .inr (d b h)⟩
theorem Local.neg {n : N M} (l : Local n P) : Local n (fun a => ¬P a) :=
  fun a b e h q => h (l b a (fun i u => (e i u).symm) q)
theorem Local.overt {n : N M} (l : Local n P) : Overt P :=
  fun _ d => ⟨n,fun _ e => l _ _ e d⟩

theorem open_code {F : N M → Real M → Prop} (d : ChoiceDef M F) (p : ∀ i, Overt (F i)) :
    ∃ U : Real M, ∀ i a, OpenAt U i a ↔ F i a := by
  let T := fun i w => ∀ a : Real M, InCyl a w → F i a
  let n := Num.norm (V.root M)
  let a := RV.view (V.last (base M))
  obtain ⟨U,e⟩ := mark_set T (by apply allR; exact (inCylD a n.hi.up).imp (d n.lo.up a))
  refine ⟨U,fun i a => ⟨fun ⟨w,h,c⟩ => (e _ _).mp h a c,fun h => ?_⟩⟩
  obtain ⟨m,u⟩ := p i a h
  exact ⟨_,(e _ _).mpr (fun b l => u b (agreeCyl l)),own a m⟩

theorem solo_open (d : Region M P) (p : Overt P) :
    ∃ U : Real M, ∀ a, OpenAt U 0 a ↔ P a := by
  obtain ⟨U,e⟩ := open_code (F:=fun _ => P) (fun _ r => d r) (fun _ => p)
  exact ⟨U,e 0⟩

def Under (V U : Real M) (j m : N M) :=
  ∀ n a, stage V j n a → m ≤ n ∧ stage U 0 n a
theorem shrink (U : Real M) (j m : N M) (d : Region M P) (p : Overt P) :
    ∃ V : Real M, Under V U j m ∧ ∀ a, OpenAt V j a ↔ OpenAt U 0 a ∧ P a := by
  let T := fun w => m ≤ lo w ∧ ∀ a : Real M, InCyl a w → stage U 0 (lo w) a ∧ P a
  let w := (Num.norm (V.root M)).hi
  let a := RV.view (V.last (base M))
  obtain ⟨V,e⟩ := mark_set (fun _ => T) (by
    apply D.and ((Num.const _).le w.lo)
    apply allR
    exact (inCylD a w.up).imp ((stageD (RV.const _) (Num.const _) w.lo.up a).and (d a)))
  refine ⟨V,?_,fun x => ?_⟩
  · rintro n x ⟨v,l,h,c⟩
    obtain ⟨b,g⟩ := (e _ _).mp h
    exact ⟨ll b l,stage_mono l x (g x c).1⟩
  constructor
  · rintro ⟨v,h,c⟩
    obtain ⟨b,g⟩ := ((e _ _).mp h).2 _ c
    exact ⟨stage_open _ b,g⟩
  · rintro ⟨h,t⟩
    obtain ⟨n,b⟩ := (covered _ _ _).mp h
    obtain ⟨l,g⟩ := p _ t
    let r := plus m (plus n l)
    refine ⟨_,(e _ _).mpr ?_,own x r⟩
    unfold T; rw [Cyl,lo_tab]
    refine ⟨leP _ _,fun y c => ?_⟩
    have q := agreeCyl (a:=x) (n:=r) c
    exact ⟨stageL _ _ _ _ _ q (stage_mono (ll (leP _ _) (leQ _ _)) _ b),
      g _ (q.mono (ll (leQ _ _) (leQ _ _)))⟩
end IU821FO

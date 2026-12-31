import MartinLR.Recovery.Pieces
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading Listing.Lottery.Shift
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

/-- A dyadic estimate for a monotone exhaustion of arbitrary internal
sets follows by simultaneously opening the whole sequence off one piece. -/
theorem exhaustion (ad : AD M) (d : ChoiceDef M F) (l : nested F)
    (p : ∀ i, Thin (F i) (S j)) : Thin (discarded F) j := by
  obtain ⟨U,V,u,v⟩ := open_rows ad d (S j)
  let T := fun n x => OpenAt U 0 x ∨ ∃ i, i ≤ n ∧ OpenAt V i x
  have a : ChoiceDef M T := by
    intro Γ A n x t r
    apply D.or (openD (RV.const _) (Num.const _) r)
    apply D.exN
    let i := Num.norm (IU823FO.V.last A)
    exact (i.le t.up).and (openD (RV.const _) i r.up)
  have b : nested T := by
    intro m n e x h
    exact h.imp_right fun ⟨i,t,w⟩ => ⟨i,ll t e,w⟩
  have c (n) : Overt (T n) := by
    rintro x (h | ⟨i,e,h⟩)
    · obtain ⟨m,t⟩ := openO _ _ _ h
      exact ⟨m,fun y w => .inl (t y w)⟩
    obtain ⟨m,t⟩ := openO _ _ _ h
    exact ⟨m,fun y w => .inr ⟨i,e,t y w⟩⟩
  have g (n) : Thin (T n) j := by
    apply (u.either (p n)).sub
    intro x t
    by_cases h : OpenAt U 0 x
    · exact .inl h
    obtain ⟨i,e,w⟩ := t.resolve_left h
    exact .inr (l e _ ((v _ h i).mpr w))
  apply (union_price a b c g).sub
  rintro x ⟨n,t⟩
  by_cases h : OpenAt U 0 x
  · exact ⟨n,.inl h⟩
  exact ⟨n,.inr ⟨n,refl _,(v _ h _).mp t⟩⟩

def Recurrent (F : N M → N M → Real M → Prop) (x : Real M) :=
  ∃ m, ∃ r, ∀ q, r ≤ q → F m q x

def Def2 (M : Model.{u}) (B : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J : Γ → N M} {X : Γ → Real M},
    Num A I → Num A J → RV A X → D A (fun z => B (I z) (J z) (X z))

theorem recurrent_price (ad : AD M) {B : N M → N M → Real M → Prop}
    (d : Def2 M B) (l : ∀ i j, i ≤ j → ∀ q x, B i q x → B j q x)
    (p : ∀ m, FirstJump.Coding.Internal.Later (fun q => Thin (B m q) (S j))) :
    Thin (Recurrent B) j := by
  let T := fun m x => ∀ q, m ≤ q → B m q x
  have t : ChoiceDef M T := by
    intro Γ A m x a y
    apply D.allN
    let q := Num.norm (V.last A)
    exact (a.up.le q).imp (d a.up q y.up)
  have n : nested T := fun e x h q u => l _ _ e q x (h q (ll e u))
  have w (m) : Thin (T m) (S j) := by
    obtain ⟨r,v⟩ := p m
    exact (v (plus r m) (leP ..)).sub fun _ h => h _ (leQ ..)
  apply (exhaustion ad t n w).sub
  rintro x ⟨m,r,g⟩
  exact ⟨plus m r,fun q u => l m _ (leP ..) q x (g q (ll (leQ ..) u))⟩
end MartinLR.Recovery.Hidden

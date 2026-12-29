import RR.ModelErrorGrid
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {Z : Real M → Prop} {X : Real M → Real M}
variable {Y : N M → N M → Real M} {w t : N M}

theorem eventual_all (ad : AD M) (d : ChoiceDef M P) (u : nested P)
    (h : ∀ x, ∃ i, P i x) (b : N M) : ∃ n, Thin (fun x => ¬P n x) b := by
  obtain ⟨U,C,l,e⟩ := open_rows ad d b
  let T := fun n x => stage U 0 n x ∨ ∃ i, i ≤ n ∧ stage C i n x
  have a : ChoiceDef M T := by
    intro Γ A I X i x
    apply D.or (stageD (RV.const _) (Num.const _) i x)
    apply D.exN
    let j := Num.norm (V.last A)
    exact (j.le i.up).and (stageD (RV.const _) j i.up x.up)
  have f (n) : Local n (T n) := by
    rintro x y r (t|⟨i,j,t⟩)
    · exact .inl (stageL _ _ _ _ _ r t)
    exact .inr ⟨i,j,stageL _ _ _ _ _ r t⟩
  have z (m n) (t : m ≤ n) (x) : T m x → T n x := by
    rintro (p|⟨i,j,p⟩)
    · exact .inl (stage_mono t _ p)
    exact .inr ⟨i,ll j t,stage_mono t _ p⟩
  obtain ⟨n,g⟩ := bounded_stage a f z (by
    intro x
    by_cases p : OpenAt U 0 x
    · obtain ⟨n,v⟩ := (covered _ _ _).mp p
      exact ⟨n,.inl v⟩
    obtain ⟨i,r⟩ := h x
    obtain ⟨j,q⟩ := (covered _ _ _).mp ((e x p i).mp r)
    exact ⟨plus i j,.inr ⟨i,leP _ _,stage_mono (leQ _ _) _ q⟩⟩)
  refine ⟨n,l.sub ?_⟩
  intro x t
  apply Classical.byContradiction; intro p
  obtain ⟨i,j,r⟩ := (g x).resolve_left (fun v => p (stage_open _ v))
  exact t (u j x ((e x p i).mpr (stage_open _ r)))

theorem trim_le (k : N M) (x : Real M) (i : N M) : bit (trim k x) i = 1 → bit x i = 1 := by
  rw [trim_bit]
  split
  · exact id
  exact fun h => (nz h.symm).elim

theorem trim_mono (l : j ≤ k) (x : Real M) (i : N M) :
    bit (trim j x) i = 1 → bit (trim k x) i = 1 := by
  rw [trim_bit,trim_bit]
  split
  next g => rw [ite_eq_left (tll g l)]; exact id
  exact fun h => (nz h.symm).elim

theorem finite_cut (ad : AD M) (u : Reading.MapD X) (v : Region M Z) (r : Inc Z)
    (o : Overt Z) (b : N M) :
    ∃ k, Thin (fun x => Z (X x) ∧ ¬Z (trim k (X x))) b := by
  let P := fun k x => Z (X x) → Z (trim k (X x))
  have d : ChoiceDef M P := fun i x => (v (u x)).imp (v (trimD i (u x)))
  have w : nested P := fun l x h t => r _ _ (trim_mono l _) (h t)
  have h (x) : ∃ i, P i x := by
    by_cases l : Z (X x)
    · obtain ⟨i,t⟩ := o _ l
      exact ⟨i,fun _ => t _ (fun _ h => (trim_agree _ _ _ h).symm)⟩
    exact ⟨0,fun g => (l g).elim⟩
  obtain ⟨k,y⟩ := eventual_all ad d w h b
  exact ⟨k,y.sub fun _ g p => g.2 (p g.1)⟩

theorem finiteD (c : Coins m) (p : Coins w) (y : LawsD Y) (n t : N M) :
    Reading.MapD (finiteStream c p Y n t) := by
  intro Γ A X x
  let i := Num.norm (V.last A)
  exact thresholdD (B:=fun z i => Y i (Grid.digit p (lane (S i) (X z))))
    (Num.const n) (Num.const t) (c.drawD x) (y i (Grid.digitD p (laneD i.s x.up)))

theorem finite_test (c : Coins m) (p : Coins w) (y : LawsD Y) (n t : N M)
    (Z : Real M → Prop) : Local (Grid.blockDepth c p n) (fun x => Z (finiteStream c p Y n t x)) :=
  fun _ _ h => by dsimp only; rw [finite_local c p Y y (refl _) t h]; exact id

end Shift
end Lottery
end Listing
end RR.Internal

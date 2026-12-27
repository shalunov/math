import IU13BWFix
import IU13BEmbEvalTotal

/-! Literal valuations using the labeled version of the original filter.
The source name belongs to the original ground, including when Y is new. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

def Covers (E : ZFCModel.{0}) (T X Y : E.obj) :=
  ∀ y, E.mem y Y → ∃ u, E.mem u X ∧ Value E T u y

theorem dCovers (E : ZFCModel.{0}) (i x y : Nat) :
    E.D (fun s => Covers E (s i) (s x) (s y)) := by
  unfold Covers
  apply ZFCModel.D.every
  apply ZFCModel.D.imp (ZFCModel.D.atom E 0 (y+1))
  apply ZFCModel.D.some
  exact (ZFCModel.D.atom E 0 (x+2)).both (dValue E (i+2) 0 1)

theorem pull (X : M.obj) (T Y : (extension A g).obj) :
    ∃ U, ∀ x, M.mem x X →
      ((extension A g).mem (check A g x) U ↔
        ∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y) := by
  let E := extension A g
  have code : E.D (fun s => ∃ y, E.mem y (s 1) ∧ Value E (s 2) (s 0) y) := by
    apply ZFCModel.D.some
    exact (ZFCModel.D.atom E 0 2).both (dValue E 3 1 0)
  obtain ⟨U,q⟩ := E.cut (check A g X) (push Y (E.env T)) _ code
  exact ⟨U,fun x hx => (q (check A g x)).trans (and_iff_right ((old_iff A g _ _).mpr hx))⟩

theorem child_old {X : M.obj} (r : Rows M X b B)
    {u : (extension A g).obj} (h : Child (extension A g) T (check A g B) u) :
    ∃ x, M.mem x X ∧ check A g x = u := by
  obtain ⟨p,_,e⟩ := h
  obtain ⟨w,hw,a⟩ := (old_members A g _ _).mp e
  obtain ⟨x,i,hx,_,rfl⟩ := r _ hw
  rw [old_ordered] at a
  exact ⟨x,hx,(ordered_inj (M := extension A g) a).1⟩

theorem name_value (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    (tf : LabelFilter A g f T) (X : M.obj)
    (c : Covers (extension A g) T (check A g X) Y) :
    ∃ B, Rows M X b B ∧ Value (extension A g) T (check A g B) Y := by
  let E := extension A g
  obtain ⟨U,u⟩ := pull A g X T Y
  obtain ⟨B,r,w⟩ := name_rows A g m inj tf X U
  obtain ⟨W,t,h⟩ := IU16410.CohenRealization.ground_transitive_cover E (check A g B)
  obtain ⟨z,v⟩ := total t T h
  have eq : z = Y := by
    apply E.laws.ext
    intro y
    constructor
    · intro hy
      obtain ⟨a,k,l⟩ := v.children.2 _ hy
      obtain ⟨x,hx,rfl⟩ := child_old A g r k
      obtain ⟨d,hd,p⟩ := (u x hx).mp ((w x hx).mpr k)
      exact (p.unique l) ▸ hd
    · intro hy
      obtain ⟨a,ha,q⟩ := c _ hy
      obtain ⟨x,hx,rfl⟩ := (old_members A g _ _).mp ha
      obtain ⟨d,p,hd⟩ := v.children.1 _ ((w x hx).mp ((u x hx).mpr ⟨y,hy,q⟩))
      exact (p.unique q) ▸ hd
  exact ⟨B,r,eq ▸ v⟩

end IU13B1.SmallNames

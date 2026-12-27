import IU1772CoverageRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Every original lower row can be activated without disturbing any
upper row, lower payload, or intersection lock. -/

def Active (M j p : ZFSet.{u}) := ReadRows M p (fun _ _ b _ => j ∈ b)
def LowerPoint (M j z p : ZFSet.{u}) := ReadRows M p (fun _ _ _ g => pair j z ∈ g)

theorem active_mono (l : Stronger M p q) (h : Active M j q) : Active M j p := by
  obtain ⟨a,ha,f,hf,b,hb,g,hg,rfl,c,_,m,_,d,_,w,_,rfl,_,lock⟩ := l
  exact rows_iff.mpr ⟨ha,hf,hb,hg,lock.1 (rows_iff.mp h).2.2.2.2⟩

theorem lower_mono (l : Stronger M p q) (h : LowerPoint M j z q) : LowerPoint M j z p := by
  obtain ⟨a,ha,f,hf,b,hb,g,hg,rfl,c,_,m,_,d,_,w,_,rfl,_,lock⟩ := l
  exact rows_iff.mpr ⟨ha,hf,hb,hg,lock.2.1 (rows_iff.mp h).2.2.2.2⟩

theorem locked_points (l : Stronger M p q) (aj : Active M j q) (ak : Active M k q)
    (ne : j ≠ k) (x : LowerPoint M j z p) (y : LowerPoint M k z p) :
    LowerPoint M j z q ∧ LowerPoint M k z q := by
  obtain ⟨a,_,f,_,b,_,g,_,rfl,c,hc,m,hm,d,hd,w,hw,rfl,_,lock⟩ := l
  obtain ⟨e,h⟩ := (lock.2.2 _ (rows_iff.mp aj).2.2.2.2 _ (rows_iff.mp ak).2.2.2.2 ne z).mp
    ⟨(rows_iff.mp x).2.2.2.2,(rows_iff.mp y).2.2.2.2⟩
  exact ⟨rows_iff.mpr ⟨hc,hm,hd,hw,e⟩,rows_iff.mpr ⟨hc,hm,hd,hw,h⟩⟩

variable (d : Data M D L V T E J X Y) (hi : i ∈ D) (l : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d) hi
include l

theorem activate (hj : j ∈ e) (p : (P₀).Conditions) :
    ∃ q : (P₀).Conditions, (P₀).le q p ∧ Active M j q.val := by
  have h := (d.site_iff hi l).mp p.property
  obtain ⟨a,ha,f,hf,b,hb,g,hg,ep,u,r,coh⟩ := h
  by_cases old : j ∈ b
  · exact ⟨p,(P₀).refl p,by rw [ep]; exact rows_iff.mpr ⟨ha,hf,hb,hg,old⟩⟩
  have W := d.space
  obtain ⟨dn,reg,_⟩ := d.true_labels hi l
  have hn := W.down d.bound l.1
  have jm := W.down (W.down d.bound l.2.2.1) hj
  have bm := insert_mem W jm hb
  have lo : Tier M e t n (insert j b) g := by
    refine ⟨?_,?_,room W d.dom dn hi hn reg r.2.2.1 jm old,r.2.2.2⟩
    · intro x hx
      exact (mem_insert_iff.mp hx).elim (fun eq => eq.symm ▸ hj) fun k => r.1 k
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (r.2.1 hz)
    exact pair_mem_prod.mpr ⟨mem_insert_of_mem _ hx,hy⟩
  have m : Prep M n t e (pack a f (insert j b) g) :=
    rows_iff.mpr ⟨ha,hf,bm,hg,u,lo,coh⟩
  refine ⟨⟨_,(d.site_iff hi l).mpr m⟩,(d.order_iff hi l).mpr ⟨m,(d.site_iff hi l).mp p.property,?_⟩,
    rows_iff.mpr ⟨ha,hf,bm,hg,mem_insert _ _⟩⟩
  rw [ep]
  exact rows_iff.mpr ⟨ha,hf,bm,hg,rows_iff.mpr ⟨ha,hf,hb,hg,Lock.refl,
    fun _ k => mem_insert_of_mem _ k,fun _ k => k,fun _ _ _ _ _ _ => Iff.rfl⟩⟩

theorem active_in_filter (hj : j ∈ e) {G : Set (P₀).Conditions} (hG : Generic P₀ G) :
    ∃ p ∈ G, Active M j p.val := by
  have W := d.space
  have v := two (W.down (W.down d.bound l.2.2.1) hj) d.dom
  obtain ⟨R,hr,h⟩ := select W (P₀).carrier_mem v
    (rowsTest W input (fun _ _ _ b _ => j ∈ b)
      (Test.mem (parameter v 0).up.up.up.up Slot.new.up))
  have sub : R ⊆ (P₀).carrier := fun x hx => ((h x).mp hx).1
  have dense (p : (P₀).Conditions) : ∃ q, (P₀).le q p ∧ q.val ∈ R := by
    obtain ⟨q,le,a⟩ := activate d hi l hj p
    exact ⟨q,le,(h _).mpr ⟨q.property,a⟩⟩
  obtain ⟨r,gr,ar⟩ := hG.meets hr sub dense
  exact ⟨_,gr,((h _).mp ar).2⟩

end MixedBV.Ground.Relative.Native.Signed
end

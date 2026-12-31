import Directed.FamilyDomain
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}
variable {D : Real M → Prop} {F : Real M → Real M}

def Covers (B : Real M) (k : N M) (F : Real M → Real M) (x : Real M) :=
  ∀ i, i < k → TLe B (column (F x) i)

theorem coversD (h : Field (fun x => (F x).v)) (u : RV A x) (l : Num A p) (v : RV A y) :
    IU823FO.D A (fun w => Covers (x w) (p w) F (y w)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt l.up).imp (D.TLe u.up (columnD (h.graph v.up) i))

theorem Rows.full_iff (ad : AD M) (r : Rows B k F D) :
    AE (Covers B k F) ↔ Positive (Covers B k F) := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro h
    have n : AE (fun x => ¬ Covers B k F x) := by
      intro i
      have q : Thin (Covers B k F) i := not_not.mp fun u => h ⟨i,u⟩
      exact q.sub fun _ b => not_not.mp b
    obtain ⟨_,a,b⟩ := (n.both p).exists_mem
    exact a b
  intro h
  have e : Region M (Covers B k F) :=
    fun y => coversD r.field (RV.const B) (Num.const k) y
  have t : Positive (fun x => D x ∧ Covers B k F x) := by
    apply Classical.byContradiction
    intro n
    have q : AE (fun x => ¬ (D x ∧ Covers B k F x)) := by
      intro j
      have y : Thin (fun x => D x ∧ Covers B k F x) j := not_not.mp fun v => n ⟨j,v⟩
      exact y.sub fun _ b => not_not.mp b
    obtain ⟨i,a⟩ := h
    exact a (((r.full.both q).mono (Q:=fun x => ¬Covers B k F x)
      (fun _ w v => w.2 ⟨w.1,v⟩)) i |>.sub fun _ z n => n z)
  obtain ⟨E,p⟩ := saturate ad (fun x => (r.region x).and (e x)) t
  apply (r.full.both (random_ae E)).mono
  rintro x ⟨a,b⟩ i l
  obtain ⟨y,d,u,v⟩ := p x b
  obtain ⟨j,w,y⟩ := r.transfer _ _ a u (join_congr B d) i l
  exact (v j w).trans ((degree_eq _ _).mp y).2

theorem concurrent (ad : AD M) (d : Region M D) (h : AE D) (B : Real M) :
    AE (fun x => D x ∧ ∀ c, TLe c B → D (Inverse.toggle x c)) := by
  let T := fun i x => D (Inverse.toggle x (Program.readout B i))
  have a : ChoiceDef M T :=
    fun i x => d (toggleD x (Program.readoutD (RV.const B) i))
  have q (i) : AE (T i) := fun k => flip_thin (Program.readout B i) (h k)
  apply (h.both (all_fair ad a q)).mono
  rintro x ⟨u,t⟩
  refine ⟨u,fun c b => ?_⟩
  obtain ⟨i,r⟩ := Finite.compile b
  simpa only [T,Program.readout_exact r] using t i

/-- One bad label may depend on x. It must fail for *all* masks and
all opposite labels of matching degree. The quantifier over programs
is internal and includes nonstandard indices. -/
def Fails (B : Real M) (k : N M) (F : Real M → Real M)
    (D : Real M → Prop) (x : Real M) :=
  D x ∧ ∃ i, i < k ∧ ∀ c, TLe c B →
    let y := Inverse.toggle x c
    D y ∧ ∃ j, j < k ∧ degree (column (F x) i) = degree (column (F y) j) ∧
      (∀ m, m < k → degree (column (F x) i) = degree (column (F y) m) → m = j) ∧
      ¬ TLe B (join (column (F x) i) (column (F y) j)) ∧
      ∀ e, ¬ Finite.Implements (join (column (F x) i) (column (F y) j)) e (bit B)

theorem Rows.dichotomy (ad : AD M) (r : Rows B k F D) :
    AE (Covers B k F) ∨ AE (Fails B k F D) := by
  apply or_iff_not_imp_left.mpr
  intro h
  have n := mt (r.full_iff ad).mpr h
  have q : AE (fun x => ¬ Covers B k F x) := by
    intro j
    have y : Thin (Covers B k F) j := not_not.mp fun v => n ⟨j,v⟩
    exact y.sub fun _ b => not_not.mp b
  apply ((concurrent ad r.region r.full B).both q).mono
  rintro x ⟨⟨a,l⟩,w⟩
  obtain ⟨i,u⟩ := not_forall.mp w
  obtain ⟨b,z⟩ := not_imp.mp u
  refine ⟨a,i,b,fun c t => ?_⟩
  obtain ⟨j,h,e,p⟩ := r.matching a (l _ t) (masked_equiv x t) b
  have v := join_le (TLe.refl _) ((degree_eq _ _).mp e).2
  have f := fun m => z (TLe.trans m v)
  exact ⟨l _ t,j,h,e,p,f,fun _ s => f (implement_le s)⟩

end Labels

end Directed

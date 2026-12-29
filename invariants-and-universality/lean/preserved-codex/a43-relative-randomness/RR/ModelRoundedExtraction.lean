import RR.ModelGridObstruction
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius Chart OpenMass
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {B b U W R D E H : Real M} {q p : Op M} {k : N M} {u l : Fn M}
variable {g : Real M → Real M} {V : N M → Real M}

theorem self_below (X : Real M) : Below X X := by
  let p : Op M := ⟨fun i => i = i,fun i => only (lo i),Check.eq ident ident,onlyPC ident.left⟩
  refine ⟨p,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed]
  simp only [Hits,Fires,p,lo_cp,true_and,only_spec]
  exact ⟨fun ⟨_,a⟩ => a,fun a => ⟨0,a⟩⟩

theorem failure_counts
    (v : ∀ x, ¬AllOpen D x → Names B q x) (d : Small D)
    (e : ∀ x, ¬AllOpen E x → ¬AllOpen D x)
    (z : ∀ x, ¬AllOpen E x → TLe (name B q x) (g x))
    (s : ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k)
    (bad : ¬∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (name B q x) r)
    (w : Inside u) (a : Small H) (y : ∀ x, ¬AllOpen H x → Single (focus p) R x)
    {t : Real M} (j : Saving u l precision V R t p) :
    ∃ n h, S (S k) ≤ n ∧ BrokenGrid B q u l V (S (S k)) n h := by
  let L := S (S k)
  obtain ⟨T,o,b⟩ := timed_code B R q (focus p) L
  have f : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (name B q x) :=
    fun x w => (name_reads (v _ w)).1
  have p₀ : ∃ n, pow n < stretch (charge T (ev L) n) (S k) := by
    apply Classical.byContradiction
    intro r
    exact bad (from_finite_counts (a:=name B q)
      (fun x i => (name_reads (v x (e x i))).2.2) z s (fun x i => f x (e x i))
      (outside_small a y _) (o (ev L)) (fun n => (total _ _).resolve_right (fun b => r ⟨n,b⟩)))
  obtain ⟨n,m⟩ := p₀
  have B₀ := budget_everywhere d f
  have c := consistency a y
  have l₀ := (grid_obstruction B₀ c (b _ _) m).1
  obtain ⟨h,r⟩ := broken w a y j (persist_clean B₀ c l₀ (fun x i => (b _ _ x i).2) m)
  exact ⟨n,h,l₀,r⟩

/-- The remaining alternative is a numerical obstruction. It applies
to every representation of the actual recovered record and every
positive table of bump rows supported in the indicated metric tents. -/
def Obstruction (b W U R : Real M) (k : N M) :=
  ∀ (u l : Fn M) (V : N M → Real M) (p : Op M),
    Brackets u → Cube u → Below (record u) R → Below R (record u) →
    Computes (Null M) l →
    (∀ n e, e < l n → ∀ x, Coordinates (draw W e x)) →
    (∀ n j e, e < l n → ∀ x, OpenAt (V n) (cp j e) x →
      ∃ i a, UnderBump (record u) (draw W e x) j i a) →
    Rows (Listing.run p (record u)) (fun n => law b (V n)) →
    ∃ n h, S (S k) ≤ n ∧ BrokenGrid (law b U) (reader M) u l V (S (S k)) n h

theorem rounded_extraction (b W : Real M) :
    ∃ U, Catalog W U ∧
    let B := law b U
    let q := reader M
    let a := name B q
    ∃ D, Field (fun x => (a x).v) ∧ Small D ∧
      (∀ x, ¬AllOpen D x → TLe b (a x) ∧ TLe x (a x)) ∧
      (∀ x y, ¬AllOpen D x → ¬AllOpen D y → degree x = degree y → degree (a x) = degree (a y)) ∧
      ∀ (g : Real M → Real M) (E R : Real M), Field (fun x => (g x).v) → Small E →
        (∀ x, ¬AllOpen E x → ¬AllOpen D x) →
        (∀ x, ¬AllOpen E x → TLe (a x) (g x) ∧ ¬TLe (g x) (a x)) →
        Positive (fun x => ¬AllOpen E x ∧ Recovers g R x) →
        (∃ x r, ¬AllOpen E x ∧ TLe r (g x) ∧ MartinLof (a x) r) ∨
          (¬Below R B ∧ ∃ k, ¬Thin (fun x => ¬AllOpen E x ∧ Recovers g R x) k ∧
            Obstruction b W U R k) := by
  obtain ⟨U,cat⟩ := catalog W
  obtain ⟨D,d,v⟩ := law_names b U
  have h := name_domain (base_below b U) v
  refine ⟨U,cat,D,name_field _ _,d,h.1,h.2,?_⟩
  intro g E R _ _ e t s
  apply Classical.or_iff_not_imp_left.mpr
  intro bad
  have high := higher_record v e t s
  obtain ⟨k,w⟩ := s
  refine ⟨high,k,w,?_⟩
  intro u l V p y c z r j m a o
  obtain ⟨p₀,L,T,δ,σ,v₀⟩ := rounded_bumps y c z r (self_below _) high j
    (precision_inside M) cat m a o
  exact failure_counts v d e (fun x l => (t x l).1) w bad y.inside δ σ v₀

end RR.Internal.Rounding

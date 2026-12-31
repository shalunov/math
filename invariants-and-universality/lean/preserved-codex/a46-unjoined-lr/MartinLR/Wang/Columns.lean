import MartinLR.Wang.Compile
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

theorem haltLocal (h : Agree a b n) (v : t ≤ n) :
    HaltCert a e t → HaltCert b e t :=
  fun p => ⟨Listing.verified_local (h.mono (ll (lo_le _) (ll (lo_le _) v))) p.1,p.2⟩

theorem haltPC (g : Computes (bit x) p) (h : Computes (bit x) q)
    (u : Computes (bit x) c) :
    Check (bit x) (fun i => HaltCert (join x (sample (p i))) (q i) (c i)) := by
  let Z := fun i => join x (sample (p i))
  have m : Computes (bit x) (fun i => bit (Z (lo i)) (hi i)) := by
    let k := (compDiv (bit x)).ap ident.right
    apply (k.right.ifz (Computes.ap (TLe.refl x) k.left)
      (samplePC (g.ap ident.left) k.left)).cong
    intro i
    unfold Z
    rcases parity (hi i) with ⟨j,t|t⟩
    · simp only [t,div_even,hi_cp,lo_cp,ite_true]
      exact (join_spec _ _ j).1.symm
    simp only [t,div_odd,hi_cp,lo_cp,ite_eq_right nz]
    exact (join_spec _ _ j).2.symm
  have v := Computes.tab (r:=fun i => bit (Z i)) u.left.left m
  have checkSample : Check (bit x) (fun i => HaltCert (sample (Cyl (Z i) (lo (lo (c i))))) (q i) (c i)) :=
    (certPC x).pre (v.pair (h.pair u)) |>.congr fun i => by simp only [Hyp.cert,lo_cp,hi_cp,Cyl]
  exact checkSample.congr fun _ => sample_correct _ _ _

def Seen (z : Real M) (e s : N M) := ∃ t, t < s ∧ HaltCert z e t

theorem seenPC (g : Computes (bit x) p) (h : Computes (bit x) q)
    (u : Computes (bit x) c) :
    Check (bit x) (fun i => Seen (join x (sample (p i))) (q i) (c i)) :=
  checkSome (T:=fun i t => HaltCert (join x (sample (p i))) (q i) t)
    (haltPC (g.ap ident.left) (h.ap ident.left) ident.right) u

theorem seenLocal (h : Agree a b n) : Seen a e n ↔ Seen b e n :=
  ⟨fun ⟨t,l,v⟩ => ⟨t,l,haltLocal h (.inr l) v⟩,
    fun ⟨t,l,v⟩ => ⟨t,l,haltLocal (fun j t => (h j t).symm) (.inr l) v⟩⟩

theorem agreeJoin (x : Real M) (h : Agree a b n) :
    Agree (join x a) (join x b) n :=
  (Marks.join_agree (fun _ _ => rfl) h).mono (leP _ _)

def colDelta (x : Real M) (j a w : N M) :=
  hi a ≤ lo w ∧ (if Seen (join x (sample w)) (hi j) (lo w) then 1 else 0) ≠ lo a

theorem colPC (x : Real M) : Tri x (colDelta x) :=
  fun p q c => (Check.le q.right c.left).both
    (Check.eq ((seenPC c p.right c.left).choose (kon 1) (kon 0)) q.left).neg

theorem col_truth (o x : Real M) (h : Full o) : Decision o (columns o x) (colDelta x) := by
  intro j b
  let U := lower o (columns o x) (lo j)
  let X := join x U
  have v : bit (columns o x) j = bit (jump X) (hi j) := by
    have u := correct h.1 x (lo j) (h.2.1 _) (hi j)
    rwa [lohi] at u
  have q : ∃ d, ∀ n, d ≤ n → (if Seen X (hi j) n then (1 : N M) else 0) =
      bit (columns o x) j := by
    rw [v]
    by_cases r : Halts X (hi j)
    · obtain ⟨t,g⟩ := r
      exact ⟨S t,fun n l => (ite_eq_left (show Seen X (hi j) n from
        ⟨t,Sle.mp l,g⟩)).trans ((jump_spec _ _).mpr ⟨t,g⟩).symm⟩
    have u : ¬ bit (jump X) (hi j) = 1 := fun t => r ((jump_spec _ _).mp t)
    have w : bit (jump X) (hi j) = 0 := ite_eq_right (fun t => u (bit_one.mpr t))
    exact ⟨0,fun n _ => (ite_eq_right (show ¬Seen X (hi j) n from
      fun ⟨t,_,g⟩ => r ⟨t,g⟩)).trans w.symm⟩
  obtain ⟨d,g⟩ := q
  have a (k n) : colDelta x j (cp b k) (Cyl U n) ↔
      k ≤ n ∧ (if Seen X (hi j) n then 1 else 0) ≠ b := by
    have t : lo (Cyl U n) = n := lo_tab _ _
    rw [colDelta,t,lo_cp,hi_cp,← seenLocal (e:=hi j) (agreeJoin x (agreeCyl (sample_mem _)))]
  constructor
  · exact fun p => ⟨d,fun ⟨n,v⟩ => ((a d n).mp v).2 ((g _ ((a d n).mp v).1).trans p)⟩
  rintro ⟨k,l⟩
  exact (g (plus k d) (leQ _ _)).symm.trans
    (Classical.byContradiction fun t => l ⟨plus k d,(a _ _).mpr ⟨leP _ _,t⟩⟩)

def colRead (i e w : N M) := cp i e < lo w ∧ bit (sample w) (cp i e) ≠ 1

theorem colReadPC (x : Real M) : Tri x colRead :=
  fun i e w => (Check.lt (i.pair e) w.left).both
    (Check.eq (samplePC w (i.pair e)) (kon 1)).neg

theorem col_read (h : Full o) (x : Real M) : Negative o x (columns o x) colRead := by
  intro i e
  have a : bit (columns o x) (cp i e) = 1 ↔ Halts (join x (lower o (columns o x) i)) e := by
    rw [correct h.1 x i (h.2.1 i),question,jump_spec]
  have l : Through o i (lo (cp i e)) := .inl (lo_cp _ _)
  rw [← a]
  constructor
  · intro t
    let n := S (cp i e)
    have p : cp i e < lo (Cyl (columns o x) n) := by rw [Cyl,lo_tab];exact next _
    have q := fits_cyl o i (columns o x) n
    exact ⟨_,⟨p,fun v => t ((q _ p l).symm.trans v)⟩,q⟩
  rintro ⟨w,⟨g,t⟩,u⟩ p
  exact t ((u _ g l).trans p)

end MartinLR.Wang

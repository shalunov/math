import RR.ModelCubeCuts
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

variable {Z : Real M}
theorem slotPC (p : Computes (Null M) f) (q : Computes (Null M) g) :
    Computes (Null M) (fun z => slot (f z) (g z)) := by
  have a := (p.pair q).pair (kon (only 0))
  exact (a.add a).succ

theorem slotD (p : Num A i) (q : Num A j) :
    Num A (fun z => slot (i z) (j z)) := by
  have a := (p.cp q).cp (Num.const (only 0))
  exact (a.add a).s

theorem moreD (v : Inside g) {u : Γ → N M}
    (p : Num A i) (q : Num A j) (a : Num A k) (b : Num A u) :
    D A (fun z => More g (i z) (j z) (k z) (u z)) := by
  have h := (FnV.fixed (comparePC (M:=M) (coordinatePC ident.left) (kon 1)
    ident.right.left ident.right.right).1).call ((slotD p q).cp (b.cp a))
  simp only [lo_cp,hi_cp] at h
  exact (bitD (chartD (FnV.fixed v)) h).eq (Num.const _)

theorem lightest (h : FixedPoint f g) (e t : N M)
    (large : ∀ w, Shows w Z → More g e w t 1) :
    ∃ w a, Shows w Z ∧ ¬More g e w t (S a) ∧ ∀ v, Shows v Z → More g e v t a := by
  let P := fun a => ∃ w, Shows w Z ∧ ¬More g e w t a
  have d : LocalPred M P := by
    intro Γ A i a
    apply D.exN
    have r := Num.norm (V.last A)
    exact (Consumer.showsD r (RV.const Z)).and
      (moreD h.1.inside (Num.const _) r (Num.const _) a.up).neg
  have q : Shows 0 Z := fun _ l => (lt0 _ (by rwa [lo_zero] at l)).elim
  obtain ⟨k,⟨w,u,r⟩,c⟩ := Machine.least (P:=P) (d (Num.norm (V.root M)))
    ⟨S (pow t),0,q,fun v => nlt (within h.1 h.2.1 (.inr v)) (next _)⟩
  rcases casesN k with rfl|⟨a,rfl⟩
  · exact (r ((coordinates h.1).low _ _ _ _ (zle _) (large w u))).elim
  exact ⟨w,a,u,r,fun j l => byContradiction (fun p => c a (next _) ⟨j,l,p⟩)⟩

def decoder (e w t : N M) : Op M where
  live z := z = z
  need z := only (compareAt (coordinate (slot e (extra w (compareAt (lo z) 1 1 (hi z))))) 1 1 t)
  test := Check.eq ident ident
  asks := onlyPC (comparePC (coordinatePC (slotPC (kon e) (extraPC (kon w)
    (comparePC ident.left (kon 1) (kon 1) ident.right)))) (kon 1) (kon 1) (kon _))

theorem decoder_bit (g : Fn M) (e w t i : N M) :
    bit (Listing.run (decoder e w t) (record g)) i = 1 ↔
      ∃ n, More g e (extra w (compareAt i 1 1 n)) t 1 := by
  rw [listed]
  apply exists_congr
  intro n
  simp only [Fires,decoder,lo_cp,hi_cp,true_and,only_spec]
  rfl

theorem decode_atom (s : FixedPoint (lawMap baseTape o) g) (z : Coordinates Z)
    (large : ∀ w, Shows w Z → More g e w t 1) : Below Z (record g) := by
  obtain ⟨w,a,u,r,c⟩ := lightest s _ _ large
  refine ⟨decoder e w t,?_⟩
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,decoder_bit]
  constructor
  · rintro ⟨n,v⟩
    apply Classical.byContradiction
    intro bad
    have y := (z.locate i 0 1 n (next 0)).resolve_left (fun l => bad ((z.origin i n).mp l))
    have j := c (extra w (compareAt i 0 1 n)) ((extra_spec _ _ _).mpr ⟨u,y⟩)
    have b := more_union s v j
    rw [comm,← as_succ] at b
    exact r b
  intro b
  obtain ⟨n,p⟩ := z.margin i b
  exact ⟨n,large _ ((extra_spec _ _ _).mpr ⟨u,p⟩)⟩

theorem light_box (s : FixedPoint (lawMap baseTape o) g) (z : Coordinates Z)
    (high : ¬Below Z (record g)) (e t : N M) :
    ∃ w, Shows w Z ∧ ¬More g e w t 1 := by
  apply Classical.byContradiction
  intro b
  exact high (decode_atom (e:=e) (t:=t) s z (fun w u => byContradiction (fun v => b ⟨w,u,v⟩)))

theorem positive_box (s : FixedPoint (lawMap baseTape o) g) (z : Coordinates Z)
    (high : ¬Below Z (record g)) (e t : N M) :
    ∃ w, Shows w Z ∧ BoundAt (record g) (coordinate (slot e w)) 0 (S 1) (S t) := by
  obtain ⟨w,u,v⟩ := light_box s z high e (S t)
  exact ⟨w,u,((coordinates s.1).locate _ _ _ _ (next _)).resolve_left v⟩

end RR.Internal.Cubical

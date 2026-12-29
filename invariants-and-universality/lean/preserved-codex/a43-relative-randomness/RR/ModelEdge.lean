import RR.ModelCompile
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Listing Computes

def selector (m L z : N M) :=
  look L (cp (lo z) (tab m (fun j => bit (sample (hi z)) (ev j))))

theorem selector_pc (m L : N M) : Computes (Null M) (selector m L) :=
  (kon L).look (ident.left.pair
    (Computes.tab (r:=fun z j => bit (sample (hi z)) (ev j)) (kon m)
      (samplePC ident.left.right (ident.right.add ident.right))))

theorem selector_eq (L : N M) (a b : Real M) (i : N M)
    (h : ev m ≤ lo s) (u : Agree (join a b) (sample s) (lo s)) :
    selector m L (cp i s) = program m L i a := by
  have r : Agree a (tape (fun j => bit (sample s) (ev j))) m := by
    have d : Inside (fun j => bit (sample s) (ev j)) := by
      let t := Num.norm (V.root M)
      exact graph_exists (bitD (RV.const _) (t.add t))
    intro j l
    rw [d.bit_tape,bit_bool,←(join_spec a b j).1]
    have p : ev (S j) ≤ ev m := sum_mono (Sle.mpr l) (Sle.mpr l)
    rw [evS] at p
    exact u _ (tll (trans (next _) (next _)) (ll p h))
  have e : tab m (fun j => bit (sample s) (ev j)) = Cyl a m := by
    let t := Num.norm (V.root M)
    have d : Inside (fun j => bit (sample s) (ev j)) :=
      graph_exists (bitD (RV.const _) (t.add t))
    have q := cyl_eq r
    rw [Cyl,Cyl,show bit (tape (fun j => bit (sample s) (ev j))) =
      (fun j => bit (sample s) (ev j)) from funext fun i => (d.bit_tape i).trans (bit_bool _ _)] at q
    exact q.symm
  simp only [selector,lo_cp,hi_cp,e,program]

variable {g : Real M → Real M} {T : N M → Real M → Real M}

/-- One enumeration list with a row for every edge. The exceptions in
the table sit at the source. The degree hypothesis uses both endpoints. -/
theorem transport (ad : AD M) (v : Field (fun t => (g t).v)) (d : FamilyD M T)
    (k n : N M) : ∃ (U : Real M) (p : Op M), Thin (OpenAt U 0) k ∧
      ∀ a, ¬OpenAt U 0 a → ∀ i, i < n →
      degree (append g a) = degree (append g (T i a)) →
        applyAt p i (visible g a) = visible g (T i a) := by
  obtain ⟨U,m,L,t,u⟩ := edge_table ad v d k n
  exact ⟨U,guarded (ev m) _ (selector_pc m L),t,fun a b i l q =>
    guarded_exact (selector_pc m L) (fun w => selector_eq (s:=w) L a (g a) i) (u a b i l q)⟩

theorem thin_level {E : Real M} (s : Small E) (k : N M) :
    Thin (fun x => AllOpen E x) k := by
  refine ⟨E,(bound_iff _ _).mpr ((small_iff E).mp s k),fun x l => l k⟩

/-- One and the same closed domain on both sides and all numerical
recodings in the finite family. No preselected transport indices. -/
theorem two_endpoints (ad : AD M) (v : Field (fun t => (g t).v))
    {E : Real M} (s : Small E)
    (inv : ∀ a b, ¬AllOpen E a → ¬AllOpen E b → degree a = degree b →
      degree (g a) = degree (g b))
    (d : FamilyD M T) (k n : N M) :
    ∃ (V : Real M) (p : Op M), Bound V k ∧
      (∀ a, ¬OpenAt V k a → ¬AllOpen E a) ∧
      ∀ i, i < n → ∀ a, ¬OpenAt V k a → ¬OpenAt V k (T i a) →
      degree a = degree (T i a) → applyAt p i (visible g a) = visible g (T i a) := by
  obtain ⟨U,p,l,u⟩ := transport ad v d (S k) n
  obtain ⟨V,b,h⟩ := l.either (thin_level s (S k))
  have q (a) (m : ¬OpenAt V k a) : ¬AllOpen E a := fun w => m (h a (.inr w))
  refine ⟨V,p,b,q,fun i j a m r e => u a (fun t => m (h a (.inl t))) i j ?_⟩
  obtain ⟨x,y⟩ := (degree_eq _ _).mp e
  obtain ⟨f,t⟩ := (degree_eq _ _).mp (inv _ _ (q _ m) (q _ r) e)
  exact (degree_eq _ _).mpr ⟨join_le (x.trans (join_l _ _)) (f.trans (join_r _ _)),
    join_le (y.trans (join_l _ _)) (t.trans (join_r _ _))⟩

end RR.Internal

import SharpActualEMPolar
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

private def emPolarCert (V : ZFCModel.{0}) (C Fl Fr Bdy ML MR w z P N : V.obj) : Prop :=
  V.sub P C ∧ V.sub N C ∧
  (∀ p, V.mem p P →
    (∀ d, V.mem d C → (V.atPair Fl p d → V.mem d N) ∧
      (V.atPair Fr p d → V.mem d P) ∧ ¬ V.atPair Bdy p d) ∨
    ∃ d, V.mem d P ∧ V.atPair Bdy p d) ∧
  ∀ p, V.mem p N →
    (∀ d, V.mem d C → (V.atPair Fl p d → V.mem d P) ∧
      (V.atPair Fr p d → V.mem d N) ∧ ¬ V.atPair Bdy p d) ∨
    ∃ d, V.mem d N ∧ V.atPair Bdy p d ∧
      ∃ l r k, V.mem l C ∧ V.mem r C ∧ V.mem k w ∧
        V.atPair Fl d l ∧ V.atPair Fr d r ∧ V.atPair ML l z ∧ V.atPair MR l (V.succ k)

private theorem emPolarCertDef (V : ZFCModel.{0}) (c l r e m n w z p q : Nat) :
    V.D (fun s => emPolarCert V (s c) (s l) (s r) (s e) (s m) (s n)
      (s w) (s z) (s p) (s q)) := by
  have edge (a b k : Nat) : V.D (fun s => V.atPair (s a) (s b) (V.succ (s k))) := by
    have test : V.D (fun s => ∃ x, x = V.succ (s k) ∧ V.atPair (s a) (s b) x) := by
      apply D.some
      apply D.both (D.succEq V 0 (k+1))
      int16410
    exact test.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  unfold emPolarCert
  int16410
  exact edge _ _ _

/-- Separate the exact two fragments in the ambient model. The certificates
range over internal sets and do not use either truth table. -/
theorem sharp_actual_em_polar_stock (G : SharpEMDecoder V) :
    ∃ P N, (∀ d, V.mem d P ↔ sharpEMUniversal G d) ∧
           (∀ d, V.mem d N ↔ sharpEMExistential G d) := by
  let env := push G.C (push G.Fl (push G.Fr (push G.Bdy (push G.ML (push G.MR
    (push V.omega (V.env V.empty)))))))
  obtain ⟨P,pos⟩ := V.cut G.C env (fun s => ∃ L M,
    emPolarCert V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) L M ∧ V.mem (s 0) L)
    (by
      apply D.some
      apply D.some
      exact (emPolarCertDef V 3 4 5 6 7 8 9 10 1 0).both (D.atom V 2 1))
  obtain ⟨N,neg⟩ := V.cut G.C env (fun s => ∃ L M,
    emPolarCert V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) L M ∧ V.mem (s 0) M)
    (by
      apply D.some
      apply D.some
      exact (emPolarCertDef V 3 4 5 6 7 8 9 10 1 0).both (D.atom V 2 0))
  change ∀ d, V.mem d P ↔ V.mem d G.C ∧ sharpEMUniversal G d at pos
  change ∀ d, V.mem d N ↔ V.mem d G.C ∧ sharpEMExistential G d at neg
  refine ⟨P,N,fun d => (pos d).trans ⟨And.right,fun h => ⟨?_,h⟩⟩,
    fun d => (neg d).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  · obtain ⟨_,_,rule,dp⟩ := h
    exact rule.1 _ dp
  · obtain ⟨_,_,rule,dn⟩ := h
    exact rule.2.1 _ dn

theorem sharp_actual_em_universal_stock (G : SharpEMDecoder V) :
    ∃ P, ∀ d, V.mem d P ↔ sharpEMUniversal G d := by
  obtain ⟨P,_,stock,_⟩ := sharp_actual_em_polar_stock G
  exact ⟨P,stock⟩

end IU13B2.Dyadic.InternalTree.Loom

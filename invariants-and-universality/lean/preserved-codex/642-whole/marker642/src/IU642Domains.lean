import IU642Readout

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


/-- Actual class objects, not a choice of representatives. -/
def X2 (M : Model.{u}) (Q : M.obj) := ∀ z, M.mem z Q ↔ ∃ x : Real M, z = cls x

def Triples (M : Model.{u}) (Q U : M.obj) :=
  M.sub U Q ∧ ∃ a b c, Three M U a b c

/-- The graph is exactly an injective sequence of length n in the
model. The empty sequence is allowed when n=0. -/
def Tuple (M : Model.{u}) (Q : M.obj) (n : N M) (t : M.obj) :=
  (∀ i : N M, i < n → M.mem (read M t i.v) Q) ∧
  (∀ i j : N M, i < n → j < n → read M t i.v = read M t j.v → i = j) ∧
  ∀ z, M.mem z t ↔ ∃ i : N M, i < n ∧ z = M.ordered i.v (read M t i.v)

def threeN (M : Model.{u}) : N M := S (S (S 0))
def Ordered3 (M : Model.{u}) (Q : M.obj) := Tuple M Q (threeN M)
def FiniteTuples (M : Model.{u}) (Q t : M.obj) := ∃ n, Tuple M Q n t
def TupleRange (M : Model.{u}) (t U : M.obj) :=
  ∀ x, M.mem x U ↔ ∃ i : N M, M.atPair t i.v x
def tupleSet (M : Model.{u}) (t : M.obj) := pick M.empty (TupleRange M t)

theorem dTuple (Q : M.obj) {t : Γ → M.obj} (x : V A t) (p : Num A i) :
    D A (fun z => Tuple M Q (i z) (t z)) := by
  unfold Tuple
  have a := Num.norm (V.last A)
  have b := Num.norm (V.last A.up)
  apply D.and
  · apply D.allN
    exact (a.lt p.up).imp ((x.up.rd a.v).mem (V.const Q))
  apply D.and
  · apply D.allN; apply D.allN
    exact (a.up.lt p.up.up).imp ((b.lt p.up.up).imp
      (((x.up.up.rd a.up.v).eq (x.up.up.rd b.v)).imp (a.up.eq b)))
  apply D.all
  apply D.iff ((V.last A).mem x.up)
  apply D.exN
  exact (b.lt p.up.up).and ((V.last A).up.eq (b.v.ord (x.up.up.rd b.v)))

theorem dTupleSet {t : Γ → M.obj} (x : V A t) : V A (fun z => tupleSet M (t z)) := by
  apply V.pick (r:=fun z => TupleRange M (t z)) (V.const _)
  unfold TupleRange; apply D.all
  apply D.iff ((V.last _).mem (V.last _).up)
  apply D.exN
  exact ((Num.norm (V.last _)).v.ord (V.last _).up).mem x.up.up.up

theorem triplesDomain (M : Model.{u}) (Q : M.obj) :
    ∃ D₀, ∀ U, M.mem U D₀ ↔ Triples M Q U := by
  have d : D (base M) (fun U => ∃ a b c, Three M U a b c) := by
    apply D.ex; apply D.ex; apply D.ex
    exact dThree (V.root _).up.up.up (V.last _).up.up (V.last _).up (V.last _)
  obtain ⟨D₀,k⟩ := sep (M.power Q) d
  exact ⟨D₀,fun U => by rw [k,M.power_spec];rfl⟩

def tupleBound (M : Model.{u}) (Q : M.obj) :=
  M.power (M.power (M.power (M.sUnion (M.pair M.omega Q))))

theorem tupleBound_mem {Q t : M.obj} {n : N M} (h : Tuple M Q n t) :
    M.mem t (tupleBound M Q) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨i,hi,rfl⟩ := (h.2.2 _).mp hz
  have u := (M.union_spec (M.pair M.omega Q) i.v).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),i.ok⟩
  have v := (M.union_spec (M.pair M.omega Q) _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),h.1 i hi⟩
  apply (M.power_spec _ _).mpr
  intro y hy
  rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro x hx <;>
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> assumption

theorem orderedDomain (M : Model.{u}) (Q : M.obj) :
    ∃ D₀, ∀ U, M.mem U D₀ ↔ Ordered3 M Q U := by
  obtain ⟨D₀,k⟩ := sep (tupleBound M Q) (dTuple Q (V.root M) (Num.const (threeN M)))
  refine ⟨D₀,fun U => ?_⟩
  rw [k]
  exact ⟨And.right,fun h => ⟨tupleBound_mem h,h⟩⟩

theorem finiteDomain (M : Model.{u}) (Q : M.obj) :
    ∃ D₀, ∀ U, M.mem U D₀ ↔ FiniteTuples M Q U := by
  have d : D (base M) (fun t => FiniteTuples M Q t) := by
    unfold FiniteTuples; apply D.exN
    exact dTuple Q (V.root M).up (Num.norm (V.last _))
  obtain ⟨D₀,k⟩ := sep (tupleBound M Q) d
  refine ⟨D₀,fun U => ?_⟩
  rw [k]
  exact ⟨And.right,fun h => ⟨h.elim (fun _ u => tupleBound_mem u),h⟩⟩
end IU823FO.CM642

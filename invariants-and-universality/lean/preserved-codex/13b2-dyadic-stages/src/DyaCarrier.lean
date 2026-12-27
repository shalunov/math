import DyaAbsolute
/-! The second carrier, computed again over the entire Cantor space of the
first extension. Finite objects in that extension descend by internal induction. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {G : Set V.obj}

structure Stock (V : ZFCModel.{0}) where
  tags : V.obj
  stems : V.obj
  hands : V.obj
  Q : V.obj
  table : Tags V V.omega (C V) tags
  stemsets : Family V tags stems
  handsets : Family V (C V) hands
  carrier : V.Rel stems hands Q (fun s _ => Stem V V.omega (C V) s)

theorem stock_exists (V : ZFCModel.{0}) : Nonempty (Stock V) := by
  obtain ⟨T,t⟩ := tags_exist V
  obtain ⟨K,k⟩ := family_exists V T
  obtain ⟨H,h⟩ := family_exists V (C V)
  obtain ⟨Q,q⟩ := V.relate K H (push V.omega (V.env (C V)))
    (fun s => Stem V (s 2) (s 3) (s 0)) (by apply dStem)
  exact ⟨T,K,H,Q,t,k,h,q⟩

def PairOK (A : Stock V) (s H : V.obj) :=
  V.mem s A.stems ∧ V.mem H A.hands ∧ Stem V V.omega (C V) s

theorem stock_pair (A : Stock V) (s H : V.obj) :
    V.mem (V.ordered s H) A.Q ↔ PairOK A s H := by
  constructor
  · intro h
    obtain ⟨a,b,u,v,p⟩ := A.carrier.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) p
    exact ⟨u,v,(A.carrier.2 _ _ u v).mp h⟩
  · exact fun h => (A.carrier.2 _ _ h.1 h.2.1).mpr h.2.2

theorem split_stock (A : Stock V) {r : V.obj} (h : V.mem r A.Q) :
    ∃ s H, PairOK A s H ∧ r = V.ordered s H := by
  obtain ⟨s,H,_,_,rfl⟩ := A.carrier.1 _ h
  exact ⟨s,H,(stock_pair A _ _).mp h,rfl⟩

theorem transferred (A : Stock V) (g : Generic (first V) G) :
    let e := emb g
    Tags (Ext g) (Ext g).omega (C (Ext g)) (e.j A.tags) ∧
    Family (Ext g) (e.j A.tags) (e.j A.stems) ∧
    Family (Ext g) (C (Ext g)) (e.j A.hands) ∧
    (Ext g).Rel (e.j A.stems) (e.j A.hands) (e.j A.Q)
      (fun s _ => Stem (Ext g) (Ext g).omega (C (Ext g)) s) := by
  intro e
  have c : C (Ext g) = e.j (C V) := (real_space g).symm
  rw [c]
  refine ⟨transferTags e A.table,transferFamily g A.stemsets,transferFamily g A.handsets,?_,?_⟩
  · intro t ht
    obtain ⟨u,h,rfl⟩ := (e.members _ _).mp ht
    obtain ⟨s,H,m,n,rfl⟩ := A.carrier.1 _ h
    exact ⟨_,_,(e.mem _ _).mpr m,(e.mem _ _).mpr n,e.ordered _ _⟩
  · intro x y hx hy
    obtain ⟨s,m,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨H,n,rfl⟩ := (e.members _ _).mp hy
    exact (e.graph _ _ _).trans ((A.carrier.2 _ _ m n).trans (transferStem e _ _ _).symm)

noncomputable def refresh (A : Stock V) (g : Generic (first V) G) : Stock (Ext g) :=
  let h := transferred A g
  ⟨(emb g).j A.tags,(emb g).j A.stems,(emb g).j A.hands,(emb g).j A.Q,
    h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem empty_stock (A : Stock V) : PairOK A V.empty V.empty := by
  have low (X) : V.sub V.empty X := fun i t => (V.laws.empty_spec i t).elim
  refine ⟨(A.stemsets _).mpr ⟨low _,empty_finite V⟩,
    (A.handsets _).mpr ⟨low _,empty_finite V⟩,V.empty,V.laws.infinity.1.1,?_,?_⟩
  · exact fun i h => (V.laws.empty_spec i h).elim
  · exact fun _ _ _ _ _ _ _ _ t => (V.laws.empty_spec _ t).elim

theorem pair_old (A : Stock V) (g : Generic (first V) G) {r : (Ext g).obj}
    (h : (Ext g).mem r (refresh A g).Q) :
    ∃ s H, PairOK A s H ∧ (Ext g).ordered ((emb g).j s) ((emb g).j H) = r := by
  obtain ⟨z,m,rfl⟩ := ((emb g).members A.Q _).mp h
  obtain ⟨s,H,t,rfl⟩ := split_stock A m
  exact ⟨_,_,t,((emb g).ordered s H).symm⟩

theorem carrier_name (A : Stock V) :
    ∃ N, Checked V (pres V).carrier A.Q N ∧
      ∀ {G : Set V.obj} (g : Generic (first V) G),
        g.name N = (refresh A g).Q ∧ (Ext g).Val (gen g) (ck g N) (refresh A g).Q := by
  obtain ⟨N,c⟩ := labels_total V (pres V).carrier A.Q
  refine ⟨N,c,?_⟩
  intro G g
  have e : (refresh A g).Q = g.name N := check_eq (pres V) g c
  exact ⟨e.symm,e.symm ▸ (show (Ext g).Val (gen g) (ck g N) (g.name N) from literal_val (pres V) g N)⟩

end IU13B2.Dyadic

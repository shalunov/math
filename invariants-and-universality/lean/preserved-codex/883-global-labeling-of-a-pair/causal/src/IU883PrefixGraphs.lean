import IU883PrefixDecoder
open IU16410 IU823FO IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 235000
set_option maxRecDepth 8000
universe u
namespace IU883.Causal
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b : Γ → Real M}
variable {x y u v z : Real M} {n m L : N M}

theorem ev_part (h : RV A a) : RV A (fun t => evenPart (a t)) := by
  have p := Num.norm (V.last A)
  exact FnV.tape (t:=fun t i => bit (a t) (ev i)) (h.up.bit.call (p.add p))
theorem od_part (h : RV A a) : RV A (fun t => oddPart (a t)) := by
  have p := Num.norm (V.last A)
  exact FnV.tape (t:=fun t i => bit (a t) (S (ev i))) (h.up.bit.call (p.add p).s)

theorem join_unique (e : join x y = join u v) : x = u ∧ y = v := by
  constructor
  · apply Real.by_bit; intro i
    rw [← (join_spec x y i).1,e,(join_spec u v i).1]
  · apply Real.by_bit; intro i
    rw [← (join_spec x y i).2,e,(join_spec u v i).2]

theorem parts (x y : Real M) : evenPart (join x y) = x ∧ oddPart (join x y) = y :=
  join_unique (interleave_split (join x y))

theorem split_close (p : Close x y (ev L)) :
    Close (evenPart x) (evenPart y) L ∧ Close (oddPart x) (oddPart y) L := by
  rw [← interleave_split x,← interleave_split y] at p
  constructor
  · intro i t
    exact (join_spec _ _ i).1.symm.trans
      ((p _ (trans (next _) (evlt t))).trans (join_spec _ _ i).1)
  · intro i t
    exact (join_spec _ _ i).2.symm.trans ((p _ (evlt t)).trans (join_spec _ _ i).2)

def Stream (z : Real M) := encode (evenPart z) (oddPart z)
theorem stream_spec (x y : Real M) : Stream (join x y) = encode x y := by
  rw [Stream,(parts x y).1,(parts x y).2]

/-- Internal graph with direct ordered-pair inputs. -/
def Exact (M : Model.{u}) (T : M.obj) := ∀ q, M.mem q T ↔
  ∃ x y : Real M, q = M.ordered (M.ordered x.v y.v) (encode x y).v

theorem table (M : Model.{u}) : ∃ T, Exact M T := by
  let F := fun z : Real M =>
    M.ordered (M.ordered (evenPart z).v (oddPart z).v) (Stream z).v
  have r := RV.view (V.root M)
  have h := ev_part r
  have k := od_part r
  obtain ⟨T,e⟩ := real_range F ((h.v.ord k.v).ord (encode_v h k).v)
  refine ⟨T,fun q => (e q).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,rfl⟩
    exact ⟨evenPart z,oddPart z,rfl⟩
  · rintro ⟨x,y,rfl⟩
    refine ⟨join x y,?_⟩
    unfold F
    rw [stream_spec,(parts x y).1,(parts x y).2]

theorem table_read {T : M.obj} (h : Exact M T) (x y : Real M) :
    value T x y = (encode x y).v := by
  apply pick_spec (p:=M.atPair T (M.ordered x.v y.v)) ((h _).mpr ⟨x,y,rfl⟩)
  intro z p
  obtain ⟨u,v,t⟩ := (h _).mp p
  obtain ⟨l,r⟩ := op_inj t
  obtain ⟨a,b⟩ := op_inj l
  obtain rfl : x = u := Real.ext a
  obtain rfl : y = v := Real.ext b
  exact r

def Realization (M : Model.{u}) (F : Real M → Real M) (G : M.obj) (c : Real M) :=
  Coded M G c ∧ ∀ x : Real M, read M G x.v = (F x).v

theorem continuous_graph (F : Real M → Real M) (d : RV (base M) (fun z => F (view M z)))
    (p : ∀ i : N M, ∃ k : N M, ∀ x y, Close x y k → bit (F x) i = bit (F y) i) :
    ∃ G c, Realization M F G c := by
  obtain ⟨G,m,e⟩ := realize (C M) (C M) _ d.v (fun _ _ => real_mem _)
  have eq (x : Real M) : read M G x.v = (F x).v := by
    rw [e _ (real_mem _),view_eq]
  have l : Local M G := by
    intro x i
    obtain ⟨k,a⟩ := p i
    refine ⟨headWord x k,cylinder_self _ _,fun y g => ?_⟩
    have h : Close x y k := by
      intro j t
      have b := g j (by rwa [prefix_len])
      rw [prefix_read _ t,bit_bool] at b
      exact b.symm
    rw [eq,eq,bit_test,bit_test,a x y h]
  obtain ⟨c,k⟩ := real_code m l
  exact ⟨G,c,k,eq⟩

theorem stream_coded (M : Model.{u}) : ∃ G c, Realization M Stream G c := by
  have r := RV.view (V.root M)
  refine continuous_graph Stream (encode_v (ev_part r) (od_part r)) ?_
  intro i
  refine ⟨ev (S i),fun x y t => ?_⟩
  obtain ⟨a,b⟩ := split_close t
  exact causal a b i (tll (next i) (leP _ _))

theorem decoder_coded (M : Model.{u}) :
    ∃ D E c b, Realization M rowZero D c ∧ Realization M rowOne E b := by
  obtain ⟨D,c,l⟩ := continuous_graph rowZero (row_zero_v (RV.view (V.root M)))
    (fun i => ⟨ev (S i),fun _ _ h => (decoder_prefix h).1 i (next _)⟩)
  obtain ⟨E,b,r⟩ := continuous_graph rowOne (row_one_v (RV.view (V.root M)))
    (fun i => ⟨ev (S i),fun _ _ h => (decoder_prefix h).2 i (next _)⟩)
  exact ⟨D,E,c,b,l,r⟩

/-- A single internal real determines membership of every object q
in the exact graph T, including rejection of malformed ordered pairs. -/
def GraphCode (M : Model.{u}) (T : M.obj) (c : Real M) :=
  ∀ q, M.mem q T ↔ ∃ x y z : Real M, q = M.ordered (M.ordered x.v y.v) z.v ∧
    ∀ i : N M, M.mem i.v z.v ↔ ∃ w, M.mem (cp i w).v c.v ∧ Cylinder w (join x y)

theorem graph_code {T G : M.obj} {c : Real M} (t : Exact M T)
    (g : Realization M Stream G c) : GraphCode M T c := by
  have k (x y : Real M) (i : N M) : M.mem i.v (encode x y).v ↔
      ∃ w, M.mem (cp i w).v c.v ∧ Cylinder w (join x y) := by
    have r := g.1.2.1 (join x y) i
    rwa [g.2,stream_spec] at r
  intro q
  refine (t q).trans ⟨?_,?_⟩
  · rintro ⟨x,y,rfl⟩
    exact ⟨x,y,encode x y,rfl,k x y⟩
  · rintro ⟨x,y,z,rfl,h⟩
    have r : z = encode x y := Real.by_mem fun i => (h i).trans (k x y i).symm
    exact ⟨x,y,by rw [r]⟩

/-- The internal image is characterized by decoding and re-encoding. -/
theorem coded_image (M : Model.{u}) :
    ∃ I, (∀ q, M.mem q I ↔ ∃ x y : Real M, q = (encode x y).v) ∧
      ∀ z : Real M, M.mem z.v I ↔ encode (rowZero z) (rowOne z) = z := by
  have r := RV.view (V.root M)
  obtain ⟨I,e⟩ := real_range (fun z => (Stream z).v) (encode_v (ev_part r) (od_part r)).v
  have s (q) : M.mem q I ↔ ∃ x y : Real M, q = (encode x y).v := by
    refine (e q).trans ⟨?_,?_⟩
    · exact fun ⟨z,g⟩ => ⟨evenPart z,oddPart z,g⟩
    · rintro ⟨x,y,rfl⟩
      exact ⟨join x y,by rw [stream_spec]⟩
  refine ⟨I,s,fun z => (s _).trans ⟨?_,fun h => ⟨rowZero z,rowOne z,congrArg Real.v h.symm⟩⟩⟩
  rintro ⟨x,y,h⟩
  obtain rfl : z = encode x y := Real.ext h
  exact (on_image x y).2.2

end IU883.Causal

import IU882Quotient

open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem E0.interleave {a b c d : Real M} (h : E0 a c) (k : E0 b d) :
    E0 (join a b) (join c d) := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := k
  let n := plus i j
  refine ⟨ev n,fun m l => ?_⟩
  rcases parity m with ⟨t,rfl|rfl⟩
  · have hn : n ≤ t := (total n t).resolve_right fun u =>
      nlt l (IU823FO.trans (next _) (evlt u))
    exact (join_spec a b t).1.trans ((e t (ll (leP i j) hn)).trans (join_spec c d t).1.symm)
  · have hn : n ≤ t := (total n t).resolve_right fun u => nlt l (evlt u)
    exact (join_spec a b t).2.trans ((f t (ll (leQ i j) hn)).trans (join_spec c d t).2.symm)

theorem interleave_iff (a b c d : Real M) :
    E0 (join a b) (join c d) ↔ E0 a c ∧ E0 b d := by
  refine ⟨?_,fun ⟨h,k⟩ => h.interleave k⟩
  rintro ⟨n,h⟩
  refine ⟨⟨n,fun i e => ?_⟩,⟨n,fun i e => ?_⟩⟩
  · exact (join_spec a b i).1.symm.trans ((h _ (ll e (leP i i))).trans (join_spec c d i).1)
  · exact (join_spec a b i).2.symm.trans
      ((h _ (ll e (ll (leP i i) (.inr (next _))))).trans (join_spec c d i).2)

def evenPart (x : Real M) := tape fun i => bit x (ev i)
def oddPart (x : Real M) := tape fun i => bit x (S (ev i))

theorem interleave_split (x : Real M) : join (evenPart x) (oddPart x) = x := by
  have idn := Computes.ident (o:=bit x)
  have h := Computes.self (bitIn x)
  apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (join_spec _ _ j).1.trans (((h.ap (idn.add idn)).1.bit_tape j).trans (bit_bool _ _))
  · exact (join_spec _ _ j).2.trans
      (((h.ap (idn.add idn).succ).1.bit_tape j).trans (bit_bool _ _))

def triple (M : Model.{u}) (x y z : M.obj) := M.ordered x (M.ordered y z)
def Three (M : Model.{u}) := collect M fun t => ∃ x y z : Real M,
  t = triple M (cls x) (cls y) (cls z)
def pack (x y z : Real M) := cls (join x (join y z))

theorem pack_eq (a b c x y z : Real M) :
    pack a b c = pack x y z ↔
    triple M (cls a) (cls b) (cls c) = triple M (cls x) (cls y) (cls z) := by
  unfold pack
  rw [cls_eq,interleave_iff,interleave_iff,← cls_eq,← cls_eq,← cls_eq]
  refine ⟨?_,fun h => ⟨(op_inj h).1,op_inj (op_inj h).2⟩⟩
  rintro ⟨h,k,l⟩
  rw [h,k,l]

theorem pack_onto {q} (h : M.mem q (Q M)) :
    ∃ a b c : Real M, q = pack a b c := by
  obtain ⟨x,rfl⟩ := (q_spec _).mp h
  exact ⟨evenPart x, evenPart (oddPart x), oddPart (oddPart x),by
    rw [pack,interleave_split,interleave_split]⟩

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → Real M}
theorem vPack (h : RV A a) (k : RV A b) (l : RV A c) :
    V A (fun t => pack (a t) (b t) (c t)) := vCls (h.join (k.join l))
theorem vThree (h : RV A a) (k : RV A b) (l : RV A c) :
    V A (fun t => triple M (cls (a t)) (cls (b t)) (cls (c t))) :=
  (vCls h).ord ((vCls k).ord (vCls l))

syntax "fo882" : tactic
macro_rules
  | `(tactic| fo882) => `(tactic| first
    | with_reducible apply vPack | with_reducible apply vThree
    | with_reducible apply vCls | with_reducible apply V.degree
    | with_reducible apply RV.join | with_reducible apply vRow | fo6)
macro "iq" : tactic => `(tactic| repeat' fo882)

/-- Decode by a unique triple of classes, without choosing representatives. -/
def Unpacks (M : Model.{u}) (q t : M.obj) := ∃ a b c : Real M,
  q = pack a b c ∧ t = triple M (cls a) (cls b) (cls c)
def unpack (M : Model.{u}) (q : M.obj) := pick M.empty (Unpacks M q)

theorem unpack_pack (x y z : Real M) :
    unpack M (pack x y z) = triple M (cls x) (cls y) (cls z) := by
  apply pick_spec (p:=Unpacks M (pack x y z)) ⟨x,y,z,rfl,rfl⟩
  rintro _ ⟨a,b,c,h,rfl⟩
  exact (pack_eq _ _ _ _ _ _).mp h.symm

theorem vUnpack {f : Γ → M.obj} (d : V A f) :
    V A (fun t => unpack M (f t)) := by
  apply V.pick (r:=fun t => Unpacks M (f t)) (V.const _)
  unfold Unpacks
  iq

theorem three_spec (v) : M.mem v (Three M) ↔
    ∃ a b c : Real M, v = triple M (cls a) (cls b) (cls c) := by
  apply collect_spec
  obtain ⟨s,h⟩ := replace (Q M) (vUnpack (V.root _))
  refine ⟨s,fun t => (h t).trans ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨a,b,c,rfl⟩ := pack_onto hq
    exact ⟨a,b,c,unpack_pack a b c⟩
  · rintro ⟨a,b,c,rfl⟩
    exact ⟨pack a b c,(q_spec _).mpr ⟨_,rfl⟩,(unpack_pack _ _ _).symm⟩

end IU882

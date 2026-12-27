import IU891UniformPassed

/-! Fix the eligible table using the empty exception. For each subsequent
    exception, only the event of histories is refined. The index, schedule,
    code graph and all the tests remain the original ones. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed
open IU.SmallTests (Thin ManyThin Prefix FirstGood)
open Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

theorem Uniform.meet_two (ad : AD M) (pref : Prefix P n.v (bits M) M.omega)
    (a : Large P n.v A (bits M) M.omega) (b : Large P n.v B (bits M) M.omega) :
    ∃ U, Large P n.v U (bits M) M.omega ∧
      ∀ x, MapTo x n.v (bits M) → M.mem x U → M.mem x A ∧ M.mem x B := by
  have closed := IU892Transfer.ordered_meets (zf M) (omega M) (timed_ad M ad)
    (graph_cantor M) pref
  let f := fun j => if j = M.empty then A else B
  have d : V (base M) f := V.ite ((V.root M).eq (V.const _)) (V.const _) (V.const _)
  let F := graphOn M M.omega f
  have g : MapTo F M.omega (M.pair A B) := map_iff.mpr
    (maps_graph d (fun j _ => (M.pair_spec _ _ _).mpr (by unfold f; split <;> simp)))
  have each (j t : M.obj) (r : Get F j t) : Large P n.v t (bits M) M.omega := by
    rcases (M.pair_spec A B t).mp (g.range r) with rfl|rfl
    · exact a
    · exact b
  obtain ⟨U,h,inc⟩ := closed F g.1 each
  have occurs (j : N M) : Get F j.v (f j.v) :=
    get_iff.mpr ((mem_graph _ d _).mpr ⟨_,j.ok,rfl⟩)
  have one : (1 : N M).v ≠ M.empty := fun l => sn 0 (N.ext l)
  refine ⟨U,h,fun x hx u => ?_⟩
  have use := inc x hx u
  exact ⟨use _ _ (show Get F (0 : N M).v A by
    simpa only [f,show (0 : N M).v = M.empty from rfl,ite_true] using occurs 0),
    use _ _ (show Get F (1 : N M).v B by simpa only [f,ite_eq_right one] using occurs 1)⟩

/-- A single internal table on the original fixed prefix. The last
    universal quantifier over exceptions is inside the choice of table. -/
theorem uniform_eligible (ad : AD M) (h : RandomInCategory W T F) :
    ∃ i t, T.site i t ∧
      let n := randIndex W T F i t
      let u := T.par i t
      let H := histories n
      W.cat n ∧
      ∃ μ B L D, IU822Internal.fairCoin μ ∧ Probability μ (bits M) M.omega ∧
        Prefix (schedule W n μ) n.v (bits M) M.omega ∧
        M.mem B (wordLaw W.w n) ∧ MapTo L H (bits M) ∧
        Large (schedule W n μ) n.v D (bits M) M.omega ∧
        (∀ x, MapTo x n.v (bits M) → M.mem x D →
          M.mem x (passed W n B) ∧ Get (eligible W T F i t) x (read M L x) ∧
          goodCode (sectionAt W T F i t x) (assigned L x) ∧
          ∀ j, Thin (test H u L j) x (bits M) M.omega) ∧
        (∀ j, MapTo (test H u L j) (cross M H (bits M)) (bits M) ∧
          ManyThin (schedule W n μ) n.v (test H u L j) (bits M) M.omega) ∧
        (∀ e, Fair M (fun z => ¬ M.mem (encode z) e) →
          ∃ V, Large (schedule W n μ) n.v V (bits M) M.omega ∧
            ∀ x, MapTo x n.v (bits M) → M.mem x V → M.mem x D ∧
              ∃ j : N M, ∃ v, Get (bank H u L) j.v v ∧ ¬ FirstGood v x e (bits M) M.omega) := by
  obtain ⟨i,t,s,cat,_,μ,hm,prob,pref,r⟩ := random_in_category_obstruction ad h
  let n := randIndex W T F i t
  let u := T.par i t
  let H := histories n
  have l : n ≤ W.n := le_of_lt cat.1
  have empty : Fair M (fun z => ¬ M.mem (encode z) M.empty) :=
    (fair_true M).mono fun _ _ => M.empty_spec _
  obtain ⟨B,hB,_,_,g⟩ := r M.empty empty
  have big := passed_large hm l hB
  have total : TotalOn n (passed W n B) (eligible W T F i t) := by
    intro x hx p
    obtain ⟨y,a⟩ := (g x (Uniform.member.mpr hx) p).1
    exact ⟨y,(eligible_read.mp a).2.1,a⟩
  obtain ⟨L,D,lm,d,good⟩ := fixed_prefix_uniform (R:=eligible W T F i t) ad hm W n big total
  have thin (x : M.obj) (hx : MapTo x n.v (bits M)) (a : M.mem x D) :
      ∀ j, Thin (test H u L j) x (bits M) M.omega := by
    obtain ⟨p,f⟩ := good x hx a
    exact ((g x (Uniform.member.mpr hx) p).2 L f).1
  refine ⟨i,t,s,cat,μ,B,L,D,hm,prob,pref,hB,lm,d,?_,?_,?_⟩
  · intro x hx a
    obtain ⟨p,f⟩ := good x hx a
    exact ⟨p,f,(eligible_read.mp f).2.2,thin x hx a⟩
  · intro j
    exact ⟨test_map _ _ _ _,many_thin d (fun x hx a => thin x hx a j)⟩
  · intro e he
    obtain ⟨B',hb,_,_,g'⟩ := r e he
    obtain ⟨V,v,sub⟩ := meet_two ad pref d (passed_large hm l hb)
    refine ⟨V,v,fun x hx a => ?_⟩
    obtain ⟨row,p⟩ := sub x hx a
    exact ⟨row,((g' x (Uniform.member.mpr hx) p).2 L (good x hx row).2).2⟩

end IU891.Timed

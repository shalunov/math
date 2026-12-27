import IU11121RowsStairs
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def UpperRow (V : ZFCModel.{0}) (x l E j d : V.obj) :=
  ∀ z, V.mem z d ↔ V.mem z x ∧ ∃ t y, V.atPair E j t ∧ V.atPair l z y ∧ V.sub t y

variable {x' b' c' f' g' l' T' U' : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V V.omega x b c f g) (ls : Lens V R.bits R.space V.omega x h p)
  (arr : ArrayBit R U') (bl : BlockRead R U' h T') (recT : Recurrent W T')
  (rank : Ranks V x b g l)
  (P' : Data W W.omega x' b' c' f' g') (rank' : Ranks W x' b' g' l')
include G P ls arr bl recT rank P' rank'

theorem read_stair (unit : OpenUnit V (V.app g x) i)
    (mf : V.Map F V.omega Q) (st : Stairs V i F q E) (j : V.obj) :
    ∃ d, V.mem d b ∧ UpperRow V x l E j d ∧
      (ReadsEvent R V.omega h d ↔ ∃ t, V.atPair E j t ∧ W.sub (R.old t) (W.app l' T')) := by
  by_cases exist : ∃ t, V.atPair E j t
  · obtain ⟨t,e⟩ := exist
    obtain ⟨ct,ne,tx⟩ := (unit t).mp ((st _ _).mp e).2.1
    obtain ⟨d,defn⟩ := V.cut x (push t (V.env l))
      (fun z => ∃ y, V.atPair (z 2) (z 0) y ∧ V.sub (z 1) y) (by sets16410)
    obtain ⟨_,ml⟩ := rank.1
    have da (z) : V.mem z d ↔ V.mem z x ∧ V.sub t (V.app l z) := by
      rw [defn]
      exact and_congr_right fun mz => ⟨fun ⟨_,a,s⟩ => (map_at ml a).symm ▸ s,
        fun s => ⟨_,(ml.2 _ mz).2,s⟩⟩
    obtain ⟨md,rd⟩ := upper_read R G P ls arr bl recT rank P' rank' ct ne tx.1 da
    refine ⟨d,md,?_,?_⟩
    · intro z
      rw [da]
      refine and_congr_right fun mz => ⟨fun s => ⟨_,_,e,(ml.2 _ mz).2,s⟩,?_⟩
      rintro ⟨t',y,e',a,s⟩
      rw [stairs_unique mf st e e',map_at ml a]
      exact s
    rw [rd]
    exact ⟨fun s => ⟨_,e,s⟩,fun ⟨_,e',s⟩ => by rw [stairs_unique mf st e e']; exact s⟩
  exact ⟨V.empty,event_empty P.alg,fun z => iff_of_false (V.laws.empty_spec _)
    (fun ⟨_,t,_,e,_⟩ => exist ⟨t,e⟩),iff_of_false
      (avoids_null P R G (event_empty P.alg) P.empty ls.mh ls.ih) (fun ⟨t,e,_⟩ => exist ⟨t,e⟩)⟩

theorem rank_query {i' : W.obj} (unit : OpenUnit V (V.app g x) i)
    (int' : Interval W.toSets i') (mt : W.mem (W.app l' T') i')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q) (q : V.obj) :
    ∃ a, V.mem a b ∧ (∀ z, V.mem z x → V.mem (V.app l z) i →
       (V.mem z a ↔ V.mem q (V.app l z))) ∧
      (ReadsEvent R V.omega h a ↔ W.mem (R.old q) (W.app l' T')) := by
  obtain ⟨E,st⟩ := stairs V i F q
  obtain ⟨U,hU⟩ := V.relate V.omega b (push x (push l (V.env E)))
    (fun z => UpperRow V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold UpperRow;sets16410)
  have step := read_stair R G P ls arr bl recT rank P' rank' unit mf st
  obtain ⟨p,mp,ev⟩ := select hU (fun j _ => by
    obtain ⟨d,md,da,_⟩ := step j
    exact ⟨d,md,da⟩)
  obtain ⟨a,ma,un⟩ := union_event P.alg.2.1 mp
  obtain ⟨_,ml⟩ := rank.1
  have int : Interval V.toSets i := ⟨_,P.full,unit⟩
  refine ⟨a,ma,?_,?_⟩
  · intro z mz mi
    rw [un,stairs_old sq mf of' st int mi]
    constructor
    · rintro ⟨j,mj,m⟩
      obtain ⟨_,t,y,e,edge,s⟩ := (ev j mj z).mp m
      exact ⟨j,t,mj,e,by rw [map_at ml edge];exact s⟩
    rintro ⟨j,t,mj,e,s⟩
    exact ⟨j,mj,(ev j mj z).mpr ⟨mz,_,_,e,(ml.2 _ mz).2,s⟩⟩
  rw [read_union P R G ls mp un,stairs_new R sq mf of' st int int' mt]
  have read (j) (mj : V.mem j V.omega) :
      ReadsEvent R V.omega h (V.app p j) ↔ ∃ t, V.atPair E j t ∧ W.sub (R.old t) (W.app l' T') := by
    obtain ⟨d,_,da,rd⟩ := step j
    have eq := V.laws.ext (V.app p j) d (fun z => (ev j mj z).trans (da z).symm)
    rw [eq,rd]
  exact ⟨fun ⟨j,mj,m⟩ => by obtain ⟨t,e,s⟩ := (read j mj).mp m;exact ⟨j,t,mj,e,s⟩,
         fun ⟨j,t,mj,e,s⟩ => ⟨j,mj,(read j mj).mpr ⟨t,e,s⟩⟩⟩

end
end IU11121.Spectra.FreshRows

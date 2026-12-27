import IU11121ProbeRays
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem cut_strict (cx : Cut V.toSets x) (ct : Cut V.toSets t) :
    LT V.toSets x t ↔ ∃ q, V.mem q t ∧ ¬ V.mem q x := by
  constructor
  · intro h
    by_contra no
    exact h.2 (sub_eq (V := V) h.1 (fun q hq => by_contra fun v => no ⟨q,hq,v⟩))
  rintro ⟨q,qt,nx⟩
  exact ⟨(cut_total cx ct).resolve_right (fun m => nx (m _ qt)),fun e => nx (e.symm ▸ qt)⟩

def Tick (V : ZFCModel.{0}) (p f q t a : V.obj) :=
  ∀ z, V.mem z a ↔ V.mem z p ∧ V.mem q t ∧ ∃ y, V.atPair f z y ∧ ¬ V.mem q y

theorem tick_iff (mf : V.Map f p i) :
    Tick V p f q t a ↔ ∀ z, V.mem z a ↔ V.mem z p ∧ V.mem q t ∧ ¬ V.mem q (V.app f z) := by
  refine forall_congr' fun z => iff_congr Iff.rfl (and_congr_right fun hz => and_congr_right fun _ => ?_)
  exact ⟨fun ⟨_,m,n⟩ h => n ((map_at mf m) ▸ h),fun n => ⟨_,(mf.2 _ hz).2,n⟩⟩

theorem DiagramSet.axis {left : Bool} (db : DiagramSet V i p Q L b) (pool : Pool V p L)
    (pr : ProdSet V.toSets i i p) (av : AxisValue V i p f left)
    (sq : ProdSet V.toSets V.omega V.omega Q) (bi : BorelI V.toSets i c) :
    Meas V.toSets p b i c f := by
  have sig := db.sigma pool pr
  obtain ⟨_,_,int⟩ := bi.1
  refine generated_read sig bi.2 av.1 ?_
  rintro a ⟨t,ht,ray⟩
  have ct := ((int _).mp ht).1
  have nz := V.laws.infinity.1.1
  obtain ⟨l,ml,ol⟩ := onto_of_small (V.omega_square sq) ⟨_,(prod_mem sq).mpr ⟨nz,nz⟩⟩
  obtain ⟨S,hS⟩ := V.relate V.omega b (push l (push p (push f (V.env t))))
    (fun z => ∃ q, V.atPair (z 2) (z 0) q ∧ Tick V (z 3) (z 4) q (z 5) (z 1))
    (by unfold Tick; sets16410)
  obtain ⟨g,mg,val⟩ := select hS (by
    intro n hn
    obtain ⟨u,hu,eq⟩ := db.bit pool pr av (ml.2 _ hn).1
    by_cases m : V.mem (V.app l n) t
    · obtain ⟨r,dr⟩ := difference V.laws p u
      refine ⟨_,sig.2.2.1 _ _ _ sig.2.1 hu dr,_,(ml.2 _ hn).2,(tick_iff (V := V) av.1).mpr ?_⟩
      intro z
      change V.mem z r ↔ V.mem z p ∧ V.mem (V.app l n) t ∧ ¬ V.mem (V.app l n) (V.app f z)
      rw [dr,eq]; tauto
    obtain ⟨r,dr⟩ := difference V.laws p p
    refine ⟨_,sig.2.2.1 _ _ _ sig.2.1 sig.2.1 dr,_,(ml.2 _ hn).2,(tick_iff (V := V) av.1).mpr ?_⟩
    intro z
    change V.mem z r ↔ V.mem z p ∧ V.mem (V.app l n) t ∧ ¬ V.mem (V.app l n) (V.app f z)
    rw [dr]; tauto)
  have ev (n) (hn : V.mem n V.omega) : Tick V p f (V.app l n) t (V.app g n) := by
    obtain ⟨q,e,h⟩ := val _ hn
    change V.atPair l n q at e
    rw [map_at ml e]
    exact h
  obtain ⟨u,hu,un⟩ := union_event (V := V) sig mg
  refine ⟨u,hu,?_⟩
  intro z
  rw [un]
  constructor
  · rintro ⟨n,hn,m⟩
    obtain ⟨zp,qt,nx⟩ := ((tick_iff av.1).mp (ev n hn) _).mp m
    have xi := (av.1.2 z zp).1
    exact ⟨zp,(ray _).mpr ⟨xi,(cut_strict ((int _).mp xi).1 ct).mpr ⟨_,qt,nx⟩⟩⟩
  rintro ⟨zp,za⟩
  obtain ⟨xi,lt⟩ := (ray _).mp za
  obtain ⟨q,qt,nq⟩ := (cut_strict ((int _).mp xi).1 ct).mp lt
  obtain ⟨m,n,⟨hm,hn,_,e⟩,_⟩ := (ct.2.1 _ qt).1
  obtain ⟨o,ho,rfl⟩ := ol q ((sq _).mpr ⟨_,_,hm,hn,e⟩)
  exact ⟨_,ho,((tick_iff av.1).mp (ev o ho) _).mpr ⟨zp,qt,nq⟩⟩

end
end IU11121.Spectra

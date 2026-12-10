-- shard-weight: 53749 heavy=false
import PkLaw.Basic
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace PkLaw.Gen.Cross8
private theorem appEq {a b c d : List α} (h : a = c) (k : b = d) : a ++ b = c ++ d := h ▸ k ▸ rfl
private theorem splitMissingSection (t : TargetDoc) (a b : List CrossRef) :
  crossMissingSectionFaults t (a ++ b) = crossMissingSectionFaults t a ++ crossMissingSectionFaults t b := PkLaw.filterMap_append _ a b
private theorem splitOmittedSection (t : TargetDoc) (a b : List CrossRef) :
  crossOmittedSectionFaults t (a ++ b) = crossOmittedSectionFaults t a ++ crossOmittedSectionFaults t b := PkLaw.filterMap_append _ a b
private theorem splitMissingSub (t : TargetDoc) (a b : List CrossRef) :
  crossMissingSubFaults t (a ++ b) = crossMissingSubFaults t a ++ crossMissingSubFaults t b := PkLaw.filterMap_append _ a b
private theorem splitOmittedSub (t : TargetDoc) (a b : List CrossRef) :
  crossOmittedSubFaults t (a ++ b) = crossOmittedSubFaults t a ++ crossOmittedSubFaults t b := PkLaw.filterMap_append _ a b
def target_0_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"dd/i", .inForce⟩, ⟨"dd/ii", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "3A", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:aircraft", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:aircraft material", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:Air Force", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Air Force custody", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:Air Force law", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:Air Force reward", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:airman", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:air officer", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:air signal", .inForce⟩, ⟨"xa", .inForce⟩, ⟨"xb", .inForce⟩, ⟨"def:Chief of the Air Staff", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:civil offence", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:civil prison", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:court-martial", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:criminal court", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:the Forces", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"xixa", .inForce⟩, ⟨"def:Islamic Law", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:Judge Advocate General", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:non-commissioned officer", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:provost-marshal", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:regulation", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:unit", .inForce⟩, ⟨"xxx/a", .inForce⟩, ⟨"xxx/b", .inForce⟩, ⟨"xxx/c", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:Warrant officer", .inForce⟩, ⟨"xxxii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10C", .inForce, []⟩,
   ⟨"body", "10D", .omitted, []⟩,
   ⟨"body", "10E", .omitted, []⟩,
   ⟨"body", "10F", .omitted, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩]
def target_0_sections_1 : List Section :=
  [⟨"body", "52", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, []⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"o", .inForce⟩, ⟨"p", .inForce⟩, ⟨"q", .inForce⟩, ⟨"r", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, []⟩,
   ⟨"body", "76", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"dd", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "106A", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, []⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "113", .inForce, []⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, []⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, []⟩,
   ⟨"body", "123", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "125", .omitted, []⟩,
   ⟨"body", "126", .inForce, []⟩,
   ⟨"body", "126A", .inForce, []⟩,
   ⟨"body", "127", .inForce, []⟩]
def target_0_sections_2 : List Section :=
  [⟨"body", "128", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, []⟩,
   ⟨"body", "132", .inForce, []⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩]⟩,
   ⟨"body", "136", .omitted, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, []⟩,
   ⟨"body", "139", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "140", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "143", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "145", .inForce, []⟩,
   ⟨"body", "146", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "147", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "148", .inForce, []⟩,
   ⟨"body", "149", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "150", .inForce, []⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, []⟩,
   ⟨"body", "154", .inForce, []⟩,
   ⟨"body", "155", .inForce, []⟩,
   ⟨"body", "156", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "159", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, []⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "162A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "162B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "163A", .inForce, []⟩,
   ⟨"body", "163B", .inForce, []⟩,
   ⟨"body", "164", .inForce, []⟩,
   ⟨"body", "165", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, []⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, []⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, []⟩,
   ⟨"body", "177", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, []⟩,
   ⟨"body", "180", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "181", .inForce, []⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, []⟩,
   ⟨"body", "184", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "185", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "186", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "187", .inForce, []⟩,
   ⟨"body", "188", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "189", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "190", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "191", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "192", .inForce, []⟩,
   ⟨"body", "193", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "194", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "195", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "196", .inForce, []⟩,
   ⟨"body", "197", .inForce, []⟩,
   ⟨"body", "198", .inForce, []⟩,
   ⟨"body", "199", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "200", .inForce, []⟩,
   ⟨"body", "201", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:service and other debts in camp or quarters", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:representation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩]
def target_0_sections_3 : List Section :=
  [⟨"body", "202", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "203", .inForce, []⟩,
   ⟨"body", "204", .omitted, []⟩]
def target_0_sections : List Section :=
  target_0_sections_0 ++ (target_0_sections_1 ++ (target_0_sections_2 ++ (target_0_sections_3)))
def target_0 : TargetDoc := ⟨"ACT-VI-1953", target_0_sections⟩
def refs_0_0 : List CrossRef := [⟨"ORD-VIII-2001", "body:2", "ACT-VI-1953", "143", "", 151, 5, "body"⟩, ⟨"ORD-VIII-2001", "body:54", "ACT-VI-1953", "143", "", 151, 5, "body"⟩]
def refs_0 : List CrossRef := refs_0_0
def target_0_missing_sec_expected_0 : List (String × String × String) := []
theorem target_0_missing_sec_0 : crossMissingSectionFaults target_0 refs_0_0 = target_0_missing_sec_expected_0 := by decide +kernel
theorem target_0_missing_sec : crossMissingSectionFaults target_0 refs_0 = target_0_missing_sec_expected_0 := target_0_missing_sec_0
def target_0_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_0_omitted_sec_0 : crossOmittedSectionFaults target_0 refs_0_0 = target_0_omitted_sec_expected_0 := by decide +kernel
theorem target_0_omitted_sec : crossOmittedSectionFaults target_0 refs_0 = target_0_omitted_sec_expected_0 := target_0_omitted_sec_0
def target_0_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_0_missing_sub_0 : crossMissingSubFaults target_0 refs_0_0 = target_0_missing_sub_expected_0 := by decide +kernel
theorem target_0_missing_sub : crossMissingSubFaults target_0 refs_0 = target_0_missing_sub_expected_0 := target_0_missing_sub_0
def target_0_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_0_omitted_sub_0 : crossOmittedSubFaults target_0 refs_0_0 = target_0_omitted_sub_expected_0 := by decide +kernel
theorem target_0_omitted_sub : crossOmittedSubFaults target_0 refs_0 = target_0_omitted_sub_expected_0 := target_0_omitted_sub_0
def target_1_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"i", .inForce⟩, ⟨"i/a", .inForce⟩, ⟨"i/b", .inForce⟩, ⟨"i/c", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:civil offence", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:civil prison", .inForce⟩, ⟨"iva", .inForce⟩, ⟨"v", .inForce⟩, ⟨"va", .inForce⟩, ⟨"def:chief petty officer", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:commanding officer", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:court-martial", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:criminal court", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:enemy", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:flag officer", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiiia", .inForce⟩, ⟨"def:Islamic law", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:Judge Advocate General", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:long imprisonment", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:naval custody", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:naval establishment", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:naval law", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:naval reserve forces", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:naval reward", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:naval ship", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:naval vessel", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:navy", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:notification", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:offence", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:officer", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:provost-marshal", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"xxxiia", .inForce⟩, ⟨"def:sailor", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:service law", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:short imprisonment", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:subordinate officer", .inForce⟩, ⟨"xxxviii", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, []⟩,
   ⟨"body", "14D", .omitted, []⟩,
   ⟨"body", "14E", .omitted, []⟩,
   ⟨"body", "14F", .omitted, []⟩,
   ⟨"body", "15", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"i", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"iii", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"iv", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"expl", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/vi", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, [⟨"vii", .inForce⟩]⟩]
def target_1_sections_1 : List Section :=
  [⟨"body", "53", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/viii", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, []⟩,
   ⟨"body", "56", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/ix", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "60", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/xi", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "65", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"c/xii", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"xiii", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, [⟨"xiv", .inForce⟩]⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/m", .inForce⟩, ⟨"1/n", .inForce⟩, ⟨"1/o", .inForce⟩, ⟨"1/p", .inForce⟩, ⟨"1/q", .inForce⟩, ⟨"1/r", .inForce⟩, ⟨"1/s", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8A/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, []⟩,
   ⟨"body", "84", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "85", .inForce, []⟩,
   ⟨"body", "86", .inForce, []⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/expl", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99A", .inForce, []⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "102", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def target_1_sections_2 : List Section :=
  [⟨"body", "109", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "112", .inForce, []⟩,
   ⟨"body", "113", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "114", .inForce, []⟩,
   ⟨"body", "115", .inForce, []⟩,
   ⟨"body", "116", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "117", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "118", .inForce, []⟩,
   ⟨"body", "119", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "120", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "121", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "122", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "123", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "124", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩,
   ⟨"body", "126", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "127", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "128", .inForce, []⟩,
   ⟨"body", "129", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "130", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "131", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "131A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "132", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "133", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "134", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "135", .inForce, []⟩,
   ⟨"body", "136", .inForce, []⟩,
   ⟨"body", "137", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "138", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "138A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "139", .inForce, []⟩,
   ⟨"body", "140", .inForce, []⟩,
   ⟨"body", "141", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "142", .inForce, []⟩,
   ⟨"body", "143", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "143A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "144", .inForce, []⟩,
   ⟨"body", "144A", .inForce, []⟩,
   ⟨"body", "145", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "146", .inForce, []⟩,
   ⟨"body", "147", .inForce, []⟩,
   ⟨"body", "148", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "149", .inForce, []⟩,
   ⟨"body", "150", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "151", .inForce, []⟩,
   ⟨"body", "152", .inForce, []⟩,
   ⟨"body", "153", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "154", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "155", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "156", .inForce, []⟩,
   ⟨"body", "157", .inForce, []⟩,
   ⟨"body", "158", .inForce, []⟩,
   ⟨"body", "159", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "160", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "161", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "162", .inForce, []⟩,
   ⟨"body", "163", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "164", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "165", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "166", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "167", .inForce, []⟩,
   ⟨"body", "168", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "169", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "170", .inForce, []⟩,
   ⟨"body", "171", .inForce, []⟩,
   ⟨"body", "172", .inForce, []⟩,
   ⟨"body", "173", .inForce, []⟩,
   ⟨"body", "174", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "175", .inForce, []⟩,
   ⟨"body", "176", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:service and other debts in ship or naval establishment", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:representation", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:representative", .inForce⟩]⟩]
def target_1_sections_3 : List Section :=
  [⟨"body", "177", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "178", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "179", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"body", "182", .inForce, []⟩,
   ⟨"body", "183", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "184", .inForce, []⟩,
   ⟨"body", "185", .inForce, []⟩,
   ⟨"body", "186", .inForce, []⟩]
def target_1_sections : List Section :=
  target_1_sections_0 ++ (target_1_sections_1 ++ (target_1_sections_2 ++ (target_1_sections_3)))
def target_1 : TargetDoc := ⟨"ORD-XXXV-1961", target_1_sections⟩
def refs_1_0 : List CrossRef := [⟨"ORD-VIII-2001", "body:54", "ORD-XXXV-1961", "123", "", 130, 5, "body"⟩]
def refs_1 : List CrossRef := refs_1_0
def target_1_missing_sec_expected_0 : List (String × String × String) := []
theorem target_1_missing_sec_0 : crossMissingSectionFaults target_1 refs_1_0 = target_1_missing_sec_expected_0 := by decide +kernel
theorem target_1_missing_sec : crossMissingSectionFaults target_1 refs_1 = target_1_missing_sec_expected_0 := target_1_missing_sec_0
def target_1_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_1_omitted_sec_0 : crossOmittedSectionFaults target_1 refs_1_0 = target_1_omitted_sec_expected_0 := by decide +kernel
theorem target_1_omitted_sec : crossOmittedSectionFaults target_1 refs_1 = target_1_omitted_sec_expected_0 := target_1_omitted_sec_0
def target_1_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_1_missing_sub_0 : crossMissingSubFaults target_1 refs_1_0 = target_1_missing_sub_expected_0 := by decide +kernel
theorem target_1_missing_sub : crossMissingSubFaults target_1 refs_1 = target_1_missing_sub_expected_0 := target_1_missing_sub_0
def target_1_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_1_omitted_sub_0 : crossOmittedSubFaults target_1 refs_1_0 = target_1_omitted_sub_expected_0 := by decide +kernel
theorem target_1_omitted_sub : crossOmittedSubFaults target_1 refs_1 = target_1_omitted_sub_expected_0 := target_1_omitted_sub_0
def target_2_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:armed forces", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:civil armed forces", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Code", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:child", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:court", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:explosives", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:firearms", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:fine", .inForce⟩, ⟨"ha", .inForce⟩, ⟨"def:freeze", .inForce⟩, ⟨"ha/i", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:High Court", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:hijacking", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:hostage taking", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:kidnapping for ransom", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:meeting", .inForce⟩, ⟨"oa", .inForce⟩, ⟨"def:money", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:organization", .inForce⟩, ⟨"pa", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"paa", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:proscribed organization", .inForce⟩, ⟨"qa", .inForce⟩, ⟨"def:proscribed person", .inForce⟩, ⟨"r", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:Scheduled offence", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:sectarian", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:sectarian hatred", .inForce⟩, ⟨"v/va", .inForce⟩, ⟨"def:seize", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:serious", .inForce⟩, ⟨"x", .inForce⟩, ⟨"y", .inForce⟩, ⟨"z", .inForce⟩, ⟨"def:terrorist investigation", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"def:terrorist property", .inForce⟩, ⟨"aa/i", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .omitted⟩, ⟨"bb", .inForce⟩, ⟨"def:weapons", .inForce⟩, ⟨"cc", .inForce⟩]⟩,
   ⟨"body", "3", .omitted, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/ee", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"2/k", .inForce⟩, ⟨"2/l", .inForce⟩, ⟨"2/m", .inForce⟩, ⟨"2/n", .inForce⟩, ⟨"2/o", .inForce⟩, ⟨"2/p", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/ff", .inForce⟩, ⟨"1/ee", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7A", .omitted, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩]⟩,
   ⟨"body", "11CC", .inForce, []⟩,
   ⟨"body", "11D", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11E", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"1A/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11EE", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"2/d/v", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11EEE", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11EEEE", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11EEEEE", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_2_sections_1 : List Section :=
  [⟨"body", "11F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/b/i", .inForce⟩, ⟨"3/b/ii", .inForce⟩, ⟨"3/b/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "11G", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11H", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11I", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11J", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "11K", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11L", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩]⟩,
   ⟨"body", "11N", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "11O", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "11OO", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11OOO", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "11P", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11Q", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"6A", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "11R", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11S", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11T", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11U", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11V", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11W", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11WW", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11X", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1B", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .omitted⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"5", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8A", .inForce⟩, ⟨"8B", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"10/prov", .inForce⟩, ⟨"10/expl", .inForce⟩, ⟨"11", .inForce⟩, ⟨"11A", .inForce⟩, ⟨"12", .inForce⟩, ⟨"12/prov", .inForce⟩, ⟨"13", .omitted⟩, ⟨"14", .inForce⟩]⟩,
   ⟨"body", "19A", .inForce, []⟩,
   ⟨"body", "19B", .inForce, []⟩,
   ⟨"body", "19C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "20", .omitted, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "21A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/a", .inForce⟩, ⟨"9/b", .inForce⟩]⟩]
def target_2_sections_2 : List Section :=
  [⟨"body", "21AA", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/b/iv", .inForce⟩, ⟨"1/b/v", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/i", .inForce⟩]⟩,
   ⟨"body", "21C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"7/c", .inForce⟩, ⟨"7/d", .inForce⟩, ⟨"7/e", .inForce⟩, ⟨"7/f", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "21D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩]⟩,
   ⟨"body", "21E", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21EE", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21F", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21G", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21H", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21I", .inForce, []⟩,
   ⟨"body", "21J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21K", .inForce, []⟩,
   ⟨"body", "21L", .inForce, []⟩,
   ⟨"body", "21M", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .omitted, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"4B", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "26", .omitted, []⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27A", .inForce, []⟩,
   ⟨"body", "27AA", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "28A", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "39A", .inForce, []⟩,
   ⟨"body", "39B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/i", .inForce⟩, ⟨"5/ii", .inForce⟩]⟩,
   ⟨"sch3", "1", .inForce, []⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch3", "3", .inForce, []⟩,
   ⟨"sch3", "4", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩]⟩]
def target_2_sections : List Section :=
  target_2_sections_0 ++ (target_2_sections_1 ++ (target_2_sections_2))
def target_2 : TargetDoc := ⟨"ACT-XXVII-1997", target_2_sections⟩
def refs_2_0 : List CrossRef := [⟨"ACT-XXII-2020", "body:2", "ACT-XXVII-1997", "2", "z/aa", 1, 78, "body"⟩]
def refs_2 : List CrossRef := refs_2_0
def target_2_missing_sec_expected_0 : List (String × String × String) := []
theorem target_2_missing_sec_0 : crossMissingSectionFaults target_2 refs_2_0 = target_2_missing_sec_expected_0 := by decide +kernel
theorem target_2_missing_sec : crossMissingSectionFaults target_2 refs_2 = target_2_missing_sec_expected_0 := target_2_missing_sec_0
def target_2_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_2_omitted_sec_0 : crossOmittedSectionFaults target_2 refs_2_0 = target_2_omitted_sec_expected_0 := by decide +kernel
theorem target_2_omitted_sec : crossOmittedSectionFaults target_2 refs_2 = target_2_omitted_sec_expected_0 := target_2_omitted_sec_0
def target_2_missing_sub_expected_0 : List (String × String × String × String) := [("ACT-XXII-2020", "body:2", "2", "z/aa")]
theorem target_2_missing_sub_0 : crossMissingSubFaults target_2 refs_2_0 = target_2_missing_sub_expected_0 := by decide +kernel
theorem target_2_missing_sub : crossMissingSubFaults target_2 refs_2 = target_2_missing_sub_expected_0 := target_2_missing_sub_0
def target_2_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_2_omitted_sub_0 : crossOmittedSubFaults target_2 refs_2_0 = target_2_omitted_sub_expected_0 := by decide +kernel
theorem target_2_omitted_sub : crossOmittedSubFaults target_2 refs_2 = target_2_omitted_sub_expected_0 := target_2_omitted_sub_0
def target_3_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:AML/CFT", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:AML/CFT regulatory authority", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:attachment", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:beneficial owner", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:business relationship", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:CDD", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:company", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:competent authorities", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:corporate group", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:Court", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:CTR", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:DNFBPs", .inForce⟩, ⟨"xii/a", .inForce⟩, ⟨"xii/b", .inForce⟩, ⟨"xii/c", .inForce⟩, ⟨"1", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:Director General", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:financial institution", .inForce⟩, ⟨"xiv/a", .inForce⟩, ⟨"xiv/b", .inForce⟩, ⟨"xiv/c", .inForce⟩, ⟨"xiv/d", .inForce⟩, ⟨"xiv/e", .inForce⟩, ⟨"xiv/f", .inForce⟩, ⟨"xiv/g", .inForce⟩, ⟨"xiv/g/i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:FMU", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:foreign serious offence", .inForce⟩, ⟨"xvi/a", .inForce⟩, ⟨"xvi/b", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:investigating officer", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:investigating or prosecuting agency", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:legal arrangements", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:legal person", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:National Executive Committee", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:occasional transactions", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:oversight body for SRP", .inForce⟩, ⟨"xxv", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:predicate offence", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:proceeds of crime", .inForce⟩, ⟨"xxix", .inForce⟩, ⟨"def:proliferation financing", .inForce⟩, ⟨"xxx", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"xxxi", .inForce⟩, ⟨"def:property involved in money laundering", .inForce⟩, ⟨"xxxii", .inForce⟩, ⟨"def:record", .inForce⟩, ⟨"xxxiii", .inForce⟩, ⟨"def:regulator", .inForce⟩, ⟨"xxxiv", .inForce⟩, ⟨"def:reporting entity", .inForce⟩, ⟨"xxxv", .inForce⟩, ⟨"def:risk", .inForce⟩, ⟨"xxxvi", .inForce⟩, ⟨"def:SBP", .inForce⟩, ⟨"xxxvii", .inForce⟩, ⟨"def:Schedule", .inForce⟩, ⟨"xxxviii", .inForce⟩, ⟨"def:SECP", .inForce⟩, ⟨"xxxix", .inForce⟩, ⟨"def:SRB", .inForce⟩, ⟨"xl", .inForce⟩, ⟨"def:Suspicious Transaction Report", .inForce⟩, ⟨"xli", .inForce⟩, ⟨"def:targeted financial sanctions", .inForce⟩, ⟨"xlii", .inForce⟩, ⟨"def:transfer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/c", .inForce⟩, ⟨"8/d", .inForce⟩, ⟨"8/e", .inForce⟩, ⟨"8/f", .inForce⟩, ⟨"8/g", .inForce⟩, ⟨"8/h", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"4/f", .inForce⟩, ⟨"4/g", .inForce⟩, ⟨"4/h", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/j", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "6B", .inForce, []⟩,
   ⟨"body", "6C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"2", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .omitted⟩]⟩,
   ⟨"body", "7A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "7B", .inForce, []⟩,
   ⟨"body", "7C", .inForce, []⟩,
   ⟨"body", "7D", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7E", .inForce, []⟩,
   ⟨"body", "7F", .inForce, []⟩,
   ⟨"body", "7G", .inForce, []⟩,
   ⟨"body", "7H", .inForce, []⟩,
   ⟨"body", "7I", .inForce, []⟩,
   ⟨"body", "7J", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"5", .inForce⟩]⟩]
def target_3_sections_1 : List Section :=
  [⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3A", .inForce⟩, ⟨"3A/a", .inForce⟩, ⟨"3A/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "9A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/i", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"1/c/iv", .inForce⟩, ⟨"1/c/v", .inForce⟩, ⟨"1/c/vi", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .omitted⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .omitted⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"1/b/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩]
def target_3_sections_2 : List Section :=
  [⟨"sch1", "sectionI", .inForce, [⟨"109", .inForce⟩, ⟨"111", .inForce⟩, ⟨"112", .inForce⟩, ⟨"113", .inForce⟩, ⟨"115", .inForce⟩, ⟨"116", .inForce⟩, ⟨"117", .inForce⟩, ⟨"118", .inForce⟩, ⟨"119", .inForce⟩, ⟨"120", .inForce⟩, ⟨"120B", .inForce⟩, ⟨"121", .inForce⟩, ⟨"121A", .inForce⟩, ⟨"122", .inForce⟩, ⟨"161", .inForce⟩, ⟨"162", .inForce⟩, ⟨"163", .inForce⟩, ⟨"164", .inForce⟩, ⟨"165", .inForce⟩, ⟨"165A", .inForce⟩, ⟨"302", .inForce⟩, ⟨"316", .inForce⟩, ⟨"327", .inForce⟩, ⟨"336A", .inForce⟩, ⟨"336A/e", .inForce⟩, ⟨"336A/f", .inForce⟩, ⟨"336A/v", .inForce⟩, ⟨"336A/v/vi", .inForce⟩, ⟨"337K", .inForce⟩, ⟨"343", .inForce⟩, ⟨"344", .inForce⟩, ⟨"345", .inForce⟩, ⟨"346", .inForce⟩, ⟨"347", .inForce⟩, ⟨"348", .inForce⟩, ⟨"363", .inForce⟩, ⟨"364", .inForce⟩, ⟨"364A", .inForce⟩, ⟨"365A", .inForce⟩, ⟨"365B", .inForce⟩, ⟨"366", .inForce⟩, ⟨"366A", .inForce⟩, ⟨"366B", .inForce⟩, ⟨"367", .inForce⟩, ⟨"367A", .inForce⟩, ⟨"368", .inForce⟩, ⟨"369", .inForce⟩, ⟨"370", .inForce⟩, ⟨"371", .inForce⟩, ⟨"371A", .inForce⟩, ⟨"371B", .inForce⟩, ⟨"374", .inForce⟩, ⟨"376", .inForce⟩, ⟨"379", .inForce⟩, ⟨"380", .inForce⟩, ⟨"381", .inForce⟩, ⟨"381A", .inForce⟩, ⟨"382", .inForce⟩, ⟨"384", .inForce⟩, ⟨"385", .inForce⟩, ⟨"392", .inForce⟩, ⟨"395", .inForce⟩, ⟨"402", .inForce⟩, ⟨"402B", .inForce⟩, ⟨"406", .inForce⟩, ⟨"411", .inForce⟩, ⟨"412", .inForce⟩, ⟨"413", .inForce⟩, ⟨"414", .inForce⟩, ⟨"417", .inForce⟩, ⟨"421", .inForce⟩, ⟨"422", .inForce⟩, ⟨"423", .inForce⟩, ⟨"424", .inForce⟩, ⟨"465", .inForce⟩, ⟨"467", .inForce⟩, ⟨"468", .inForce⟩, ⟨"471", .inForce⟩, ⟨"474", .inForce⟩, ⟨"475", .inForce⟩, ⟨"476", .inForce⟩, ⟨"477", .inForce⟩, ⟨"477A", .inForce⟩, ⟨"482", .inForce⟩, ⟨"483", .inForce⟩, ⟨"484", .inForce⟩, ⟨"485", .inForce⟩, ⟨"486", .inForce⟩, ⟨"487", .inForce⟩, ⟨"488", .inForce⟩, ⟨"489", .inForce⟩, ⟨"489A", .inForce⟩, ⟨"489B", .inForce⟩, ⟨"489C", .inForce⟩, ⟨"489D", .inForce⟩, ⟨"489E", .inForce⟩, ⟨"493A", .inForce⟩, ⟨"496A", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩]⟩,
   ⟨"sch1", "sectionI/109", .inForce, []⟩,
   ⟨"sch1", "sectionI/111", .inForce, []⟩,
   ⟨"sch1", "sectionI/112", .inForce, []⟩,
   ⟨"sch1", "sectionI/113", .inForce, []⟩,
   ⟨"sch1", "sectionI/115", .inForce, []⟩,
   ⟨"sch1", "sectionI/116", .inForce, []⟩,
   ⟨"sch1", "sectionI/117", .inForce, []⟩,
   ⟨"sch1", "sectionI/118", .inForce, []⟩,
   ⟨"sch1", "sectionI/119", .inForce, []⟩,
   ⟨"sch1", "sectionI/120", .inForce, []⟩,
   ⟨"sch1", "sectionI/120B", .inForce, []⟩,
   ⟨"sch1", "sectionI/121", .inForce, []⟩,
   ⟨"sch1", "sectionI/121A", .inForce, []⟩,
   ⟨"sch1", "sectionI/122", .inForce, []⟩,
   ⟨"sch1", "sectionI/161", .inForce, []⟩,
   ⟨"sch1", "sectionI/162", .inForce, []⟩,
   ⟨"sch1", "sectionI/163", .inForce, []⟩,
   ⟨"sch1", "sectionI/164", .inForce, []⟩,
   ⟨"sch1", "sectionI/165", .inForce, []⟩,
   ⟨"sch1", "sectionI/165A", .inForce, []⟩,
   ⟨"sch1", "sectionI/302", .inForce, []⟩,
   ⟨"sch1", "sectionI/316", .inForce, []⟩,
   ⟨"sch1", "sectionI/327", .inForce, []⟩,
   ⟨"sch1", "sectionI/336A", .inForce, [⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"v", .inForce⟩, ⟨"v/vi", .inForce⟩]⟩,
   ⟨"sch1", "sectionI/337K", .inForce, []⟩,
   ⟨"sch1", "sectionI/343", .inForce, []⟩,
   ⟨"sch1", "sectionI/344", .inForce, []⟩,
   ⟨"sch1", "sectionI/345", .inForce, []⟩,
   ⟨"sch1", "sectionI/346", .inForce, []⟩,
   ⟨"sch1", "sectionI/347", .inForce, []⟩,
   ⟨"sch1", "sectionI/348", .inForce, []⟩,
   ⟨"sch1", "sectionI/363", .inForce, []⟩,
   ⟨"sch1", "sectionI/364", .inForce, []⟩,
   ⟨"sch1", "sectionI/364A", .inForce, []⟩,
   ⟨"sch1", "sectionI/364A", .inForce, []⟩,
   ⟨"sch1", "sectionI/365A", .inForce, []⟩,
   ⟨"sch1", "sectionI/365B", .inForce, []⟩,
   ⟨"sch1", "sectionI/366", .inForce, []⟩,
   ⟨"sch1", "sectionI/366A", .inForce, []⟩,
   ⟨"sch1", "sectionI/366B", .inForce, []⟩,
   ⟨"sch1", "sectionI/367", .inForce, []⟩,
   ⟨"sch1", "sectionI/367A", .inForce, []⟩,
   ⟨"sch1", "sectionI/368", .inForce, []⟩,
   ⟨"sch1", "sectionI/369", .inForce, []⟩,
   ⟨"sch1", "sectionI/370", .inForce, []⟩,
   ⟨"sch1", "sectionI/371", .inForce, []⟩,
   ⟨"sch1", "sectionI/371A", .inForce, []⟩,
   ⟨"sch1", "sectionI/371B", .inForce, []⟩,
   ⟨"sch1", "sectionI/374", .inForce, []⟩,
   ⟨"sch1", "sectionI/376", .inForce, []⟩,
   ⟨"sch1", "sectionI/379", .inForce, []⟩,
   ⟨"sch1", "sectionI/380", .inForce, []⟩,
   ⟨"sch1", "sectionI/381", .inForce, []⟩,
   ⟨"sch1", "sectionI/381A", .inForce, []⟩,
   ⟨"sch1", "sectionI/382", .inForce, []⟩,
   ⟨"sch1", "sectionI/384", .inForce, []⟩,
   ⟨"sch1", "sectionI/385", .inForce, []⟩,
   ⟨"sch1", "sectionI/392", .inForce, []⟩,
   ⟨"sch1", "sectionI/395", .inForce, []⟩,
   ⟨"sch1", "sectionI/402", .inForce, []⟩,
   ⟨"sch1", "sectionI/402B", .inForce, []⟩,
   ⟨"sch1", "sectionI/406", .inForce, []⟩,
   ⟨"sch1", "sectionI/411", .inForce, []⟩,
   ⟨"sch1", "sectionI/412", .inForce, []⟩,
   ⟨"sch1", "sectionI/413", .inForce, []⟩,
   ⟨"sch1", "sectionI/414", .inForce, []⟩,
   ⟨"sch1", "sectionI/417", .inForce, []⟩,
   ⟨"sch1", "sectionI/421", .inForce, []⟩,
   ⟨"sch1", "sectionI/422", .inForce, []⟩,
   ⟨"sch1", "sectionI/423", .inForce, []⟩,
   ⟨"sch1", "sectionI/424", .inForce, []⟩,
   ⟨"sch1", "sectionI/465", .inForce, []⟩,
   ⟨"sch1", "sectionI/467", .inForce, []⟩,
   ⟨"sch1", "sectionI/468", .inForce, []⟩,
   ⟨"sch1", "sectionI/471", .inForce, []⟩,
   ⟨"sch1", "sectionI/474", .inForce, []⟩,
   ⟨"sch1", "sectionI/475", .inForce, []⟩,
   ⟨"sch1", "sectionI/467", .inForce, []⟩,
   ⟨"sch1", "sectionI/476", .inForce, []⟩,
   ⟨"sch1", "sectionI/477", .inForce, []⟩,
   ⟨"sch1", "sectionI/477A", .inForce, []⟩,
   ⟨"sch1", "sectionI/482", .inForce, []⟩,
   ⟨"sch1", "sectionI/483", .inForce, []⟩,
   ⟨"sch1", "sectionI/484", .inForce, []⟩,
   ⟨"sch1", "sectionI/485", .inForce, []⟩,
   ⟨"sch1", "sectionI/486", .inForce, []⟩,
   ⟨"sch1", "sectionI/487", .inForce, []⟩,
   ⟨"sch1", "sectionI/488", .inForce, []⟩,
   ⟨"sch1", "sectionI/489", .inForce, []⟩,
   ⟨"sch1", "sectionI/489A", .inForce, []⟩,
   ⟨"sch1", "sectionI/489B", .inForce, []⟩,
   ⟨"sch1", "sectionI/489C", .inForce, []⟩,
   ⟨"sch1", "sectionI/489D", .inForce, []⟩,
   ⟨"sch1", "sectionI/489E", .inForce, []⟩,
   ⟨"sch1", "sectionI/493A", .inForce, []⟩,
   ⟨"sch1", "sectionI/496A", .inForce, []⟩,
   ⟨"sch1", "sectionI/19", .inForce, []⟩,
   ⟨"sch1", "sectionI/20", .inForce, []⟩,
   ⟨"sch1", "sectionIII", .inForce, [⟨"14", .inForce⟩]⟩,
   ⟨"sch1", "sectionIII/14", .inForce, []⟩,
   ⟨"sch1", "sectionIV", .inForce, [⟨"66", .inForce⟩, ⟨"67", .inForce⟩, ⟨"68", .inForce⟩, ⟨"69", .inForce⟩, ⟨"70", .inForce⟩]⟩,
   ⟨"sch1", "sectionIV/66", .inForce, []⟩,
   ⟨"sch1", "sectionIV/67", .inForce, []⟩,
   ⟨"sch1", "sectionIV/68", .inForce, []⟩,
   ⟨"sch1", "sectionIV/69", .inForce, []⟩,
   ⟨"sch1", "sectionIV/70", .inForce, []⟩,
   ⟨"sch1", "sectionV", .inForce, [⟨"13", .inForce⟩]⟩,
   ⟨"sch1", "sectionV/13", .inForce, []⟩,
   ⟨"sch1", "sectionVI", .inForce, []⟩,
   ⟨"sch1", "sectionVII", .inForce, [⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"22", .inForce⟩]⟩,
   ⟨"sch1", "sectionVII/17", .inForce, []⟩,
   ⟨"sch1", "sectionVII/18", .inForce, []⟩,
   ⟨"sch1", "sectionVII/19", .inForce, []⟩,
   ⟨"sch1", "sectionVII/22", .inForce, []⟩,
   ⟨"sch1", "sectionVIII", .inForce, [⟨"5", .inForce⟩, ⟨"9", .inForce⟩, ⟨"11", .inForce⟩, ⟨"13", .inForce⟩, ⟨"15", .inForce⟩, ⟨"41", .inForce⟩, ⟨"42", .inForce⟩]⟩,
   ⟨"sch1", "sectionVIII/5", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/9", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/11", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/13", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/15", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/41", .inForce, []⟩,
   ⟨"sch1", "sectionVIII/42", .inForce, []⟩,
   ⟨"sch1", "sectionX", .inForce, [⟨"9", .inForce⟩]⟩,
   ⟨"sch1", "sectionX/9", .inForce, []⟩,
   ⟨"sch1", "sectionXI", .inForce, []⟩]
def target_3_sections_3 : List Section :=
  [⟨"sch2", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩]⟩,
   ⟨"sch2", "2", .inForce, []⟩,
   ⟨"sch3", "1", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"k", .inForce⟩, ⟨"l", .inForce⟩, ⟨"m", .inForce⟩]⟩,
   ⟨"sch3", "2", .inForce, []⟩,
   ⟨"sch4", "1", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩]⟩,
   ⟨"sch4", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩]
def target_3_sections : List Section :=
  target_3_sections_0 ++ (target_3_sections_1 ++ (target_3_sections_2 ++ (target_3_sections_3)))
def target_3 : TargetDoc := ⟨"ACT-VII-2010", target_3_sections⟩
def refs_3_0 : List CrossRef := [⟨"ACT-LIII-2023", "body:20", "ACT-VII-2010", "5", "", 4, 25, "body"⟩]
def refs_3 : List CrossRef := refs_3_0
def target_3_missing_sec_expected_0 : List (String × String × String) := []
theorem target_3_missing_sec_0 : crossMissingSectionFaults target_3 refs_3_0 = target_3_missing_sec_expected_0 := by decide +kernel
theorem target_3_missing_sec : crossMissingSectionFaults target_3 refs_3 = target_3_missing_sec_expected_0 := target_3_missing_sec_0
def target_3_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_3_omitted_sec_0 : crossOmittedSectionFaults target_3 refs_3_0 = target_3_omitted_sec_expected_0 := by decide +kernel
theorem target_3_omitted_sec : crossOmittedSectionFaults target_3 refs_3 = target_3_omitted_sec_expected_0 := target_3_omitted_sec_0
def target_3_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_3_missing_sub_0 : crossMissingSubFaults target_3 refs_3_0 = target_3_missing_sub_expected_0 := by decide +kernel
theorem target_3_missing_sub : crossMissingSubFaults target_3 refs_3 = target_3_missing_sub_expected_0 := target_3_missing_sub_0
def target_3_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_3_omitted_sub_0 : crossOmittedSubFaults target_3 refs_3_0 = target_3_omitted_sub_expected_0 := by decide +kernel
theorem target_3_omitted_sub : crossOmittedSubFaults target_3 refs_3 = target_3_omitted_sub_expected_0 := target_3_omitted_sub_0
def target_4_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:author of the trust", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:beneficiary", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:breach of trust", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:competent authorities", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:department", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:director", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:district intelligence coordination committee", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:financial monitoring unit", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:home department", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:instrument of the trust", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:interest", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:investigating or prosecuting agency", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:law department", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:notice", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:provincial government", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:purpose", .inForce⟩, ⟨"q/i", .inForce⟩, ⟨"q/ii", .inForce⟩, ⟨"q/iii", .inForce⟩, ⟨"q/iv", .inForce⟩, ⟨"q/v", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:registered", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:reporting entity", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:revenue department", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:trust", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:trustee", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:trust property", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/expl", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, []⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, []⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, []⟩,
   ⟨"body", "61", .inForce, []⟩,
   ⟨"body", "62", .inForce, []⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, []⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, []⟩,
   ⟨"body", "70", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩]
def target_4_sections_1 : List Section :=
  [⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, []⟩,
   ⟨"body", "74", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, []⟩,
   ⟨"body", "83", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, []⟩,
   ⟨"body", "85", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "88", .inForce, []⟩,
   ⟨"body", "89", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, []⟩,
   ⟨"body", "94", .inForce, []⟩,
   ⟨"body", "95", .inForce, []⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, []⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, []⟩,
   ⟨"body", "107", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, []⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, []⟩,
   ⟨"body", "112", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩]
def target_4_sections : List Section :=
  target_4_sections_0 ++ (target_4_sections_1)
def target_4 : TargetDoc := ⟨"ACT-XXV-2020", target_4_sections⟩
def refs_4_0 : List CrossRef := [⟨"ACT-XV-2023", "body:29", "ACT-XXV-2020", "32", "", 31, 4, "body"⟩, ⟨"ACT-XV-2023", "body:29", "ACT-XXV-2020", "33", "", 32, 0, "body"⟩]
def refs_4 : List CrossRef := refs_4_0
def target_4_missing_sec_expected_0 : List (String × String × String) := []
theorem target_4_missing_sec_0 : crossMissingSectionFaults target_4 refs_4_0 = target_4_missing_sec_expected_0 := by decide +kernel
theorem target_4_missing_sec : crossMissingSectionFaults target_4 refs_4 = target_4_missing_sec_expected_0 := target_4_missing_sec_0
def target_4_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_4_omitted_sec_0 : crossOmittedSectionFaults target_4 refs_4_0 = target_4_omitted_sec_expected_0 := by decide +kernel
theorem target_4_omitted_sec : crossOmittedSectionFaults target_4 refs_4 = target_4_omitted_sec_expected_0 := target_4_omitted_sec_0
def target_4_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_4_missing_sub_0 : crossMissingSubFaults target_4 refs_4_0 = target_4_missing_sub_expected_0 := by decide +kernel
theorem target_4_missing_sub : crossMissingSubFaults target_4 refs_4 = target_4_missing_sub_expected_0 := target_4_missing_sub_0
def target_4_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_4_omitted_sub_0 : crossOmittedSubFaults target_4 refs_4_0 = target_4_omitted_sub_expected_0 := by decide +kernel
theorem target_4_omitted_sub : crossOmittedSubFaults target_4 refs_4 = target_4_omitted_sub_expected_0 := target_4_omitted_sub_0
def target_5_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"def:bulk-power consumer", .inForce⟩, ⟨"iia", .inForce⟩, ⟨"def:captive generating plant", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"def:Chairman", .inForce⟩, ⟨"iiia", .inForce⟩, ⟨"def:consolidated accounts", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"def:consumer", .inForce⟩, ⟨"iva", .inForce⟩, ⟨"def:consumer category", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:distribution", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"def:distribution company", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"def:distribution facilities", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"def:distribution voltage", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"def:electric power", .inForce⟩, ⟨"x", .inForce⟩, ⟨"def:electric power service", .inForce⟩, ⟨"xa", .inForce⟩, ⟨"def:electric power supplier", .inForce⟩, ⟨"xb", .inForce⟩, ⟨"def:electric power trader", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"def:generation", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"def:generation company", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"def:generation facility", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"def:inter-connection service", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"def:KESC", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"def:licence", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"def:licensee", .inForce⟩, ⟨"xviia", .inForce⟩, ⟨"def:market operator", .inForce⟩, ⟨"xviii", .inForce⟩, ⟨"def:member", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"def:minimum transmission voltage", .inForce⟩, ⟨"xixa", .inForce⟩, ⟨"def:national electricity policy", .inForce⟩, ⟨"xixb", .inForce⟩, ⟨"def:national electricity plan", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"def:national grid company", .inForce⟩, ⟨"xxa", .inForce⟩, ⟨"def:PEDO", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"xxiia", .inForce⟩, ⟨"def:provincial grid company", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"def:public sector project", .inForce⟩, ⟨"xxiv", .inForce⟩, ⟨"def:regulations", .inForce⟩, ⟨"xxiva", .inForce⟩, ⟨"def:renewable electricity", .inForce⟩, ⟨"xxiva/a", .inForce⟩, ⟨"xxiva/b", .inForce⟩, ⟨"xxivb", .inForce⟩, ⟨"def:service territory", .inForce⟩, ⟨"xxv", .omitted⟩, ⟨"xxva", .inForce⟩, ⟨"def:specified", .inForce⟩, ⟨"xxvb", .inForce⟩, ⟨"def:system operator", .inForce⟩, ⟨"xxvi", .inForce⟩, ⟨"def:transmission", .inForce⟩, ⟨"xxvii", .inForce⟩, ⟨"def:transmission facilities", .inForce⟩, ⟨"xxvii/a", .inForce⟩, ⟨"xxvii/b", .inForce⟩, ⟨"xxviia", .inForce⟩, ⟨"def:uniform tariff applicant", .inForce⟩, ⟨"xxviib", .inForce⟩, ⟨"def:uniform tariff application", .inForce⟩, ⟨"xxviii", .inForce⟩, ⟨"def:WAPDA", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/d/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/aa", .inForce⟩, ⟨"2/ab", .inForce⟩, ⟨"2/ac", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .omitted⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/i/ia", .inForce⟩, ⟨"2/j", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "8A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/a", .inForce⟩, ⟨"7/b", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "8B", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .omitted⟩]⟩,
   ⟨"body", "12A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/a/iii", .inForce⟩, ⟨"2/a/iv", .inForce⟩, ⟨"2/a/v", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/b/iii", .inForce⟩, ⟨"2/b/iv", .inForce⟩, ⟨"2/b/v", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/c/i", .inForce⟩, ⟨"2/c/ii", .inForce⟩, ⟨"2/c/iii", .inForce⟩, ⟨"2/c/iv", .inForce⟩, ⟨"2/c/v", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "12B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12C", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "12D", .inForce, []⟩,
   ⟨"body", "12E", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12F", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_5_sections_1 : List Section :=
  [⟨"body", "12G", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "12H", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "12I", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12J", .inForce, []⟩,
   ⟨"body", "12K", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "14B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "14C", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "14D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .inForce, [⟨"l", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩]⟩,
   ⟨"body", "18A", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "18B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"1A", .inForce⟩, ⟨"1A/a", .inForce⟩, ⟨"1A/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "23A", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23B", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "23C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "23D", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩]⟩,
   ⟨"body", "23E", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩]⟩,
   ⟨"body", "23F", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/b/ii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/i", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "23G", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "23H", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩]
def target_5_sections_2 : List Section :=
  [⟨"body", "27A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "27B", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "27C", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "29", .omitted, []⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"7/i", .inForce⟩, ⟨"7/ii", .inForce⟩, ⟨"7/iii", .inForce⟩, ⟨"7/iv", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩, ⟨"8/expl", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"a", .inForce⟩, ⟨"aa", .inForce⟩, ⟨"ab", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩]⟩,
   ⟨"body", "35A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_5_sections : List Section :=
  target_5_sections_0 ++ (target_5_sections_1 ++ (target_5_sections_2))
def target_5 : TargetDoc := ⟨"ACT-XL-1997", target_5_sections⟩
def refs_5_0 : List CrossRef := [⟨"ACT-XIV-2025", "body:2", "ACT-XL-1997", "2", "", 1, 91, "body"⟩, ⟨"ACT-XIV-2025", "body:2", "ACT-XL-1997", "2", "", 1, 91, "body"⟩, ⟨"ACT-XIV-2025", "body:2", "ACT-XL-1997", "3", "", 2, 29, "body"⟩]
def refs_5 : List CrossRef := refs_5_0
def target_5_missing_sec_expected_0 : List (String × String × String) := []
theorem target_5_missing_sec_0 : crossMissingSectionFaults target_5 refs_5_0 = target_5_missing_sec_expected_0 := by decide +kernel
theorem target_5_missing_sec : crossMissingSectionFaults target_5 refs_5 = target_5_missing_sec_expected_0 := target_5_missing_sec_0
def target_5_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_5_omitted_sec_0 : crossOmittedSectionFaults target_5 refs_5_0 = target_5_omitted_sec_expected_0 := by decide +kernel
theorem target_5_omitted_sec : crossOmittedSectionFaults target_5 refs_5 = target_5_omitted_sec_expected_0 := target_5_omitted_sec_0
def target_5_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_5_missing_sub_0 : crossMissingSubFaults target_5 refs_5_0 = target_5_missing_sub_expected_0 := by decide +kernel
theorem target_5_missing_sub : crossMissingSubFaults target_5 refs_5 = target_5_missing_sub_expected_0 := target_5_missing_sub_0
def target_5_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_5_omitted_sub_0 : crossOmittedSubFaults target_5 refs_5_0 = target_5_omitted_sub_expected_0 := by decide +kernel
theorem target_5_omitted_sub : crossOmittedSubFaults target_5 refs_5 = target_5_omitted_sub_expected_0 := target_5_omitted_sub_0
def target_6_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"def:prescribed", .inForce⟩, ⟨"def:Reserves", .inForce⟩, ⟨"def:reservist", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .omitted, []⟩,
   ⟨"body", "9", .omitted, []⟩]
def target_6 : TargetDoc := ⟨"ACT-XLVII-1950", target_6_sections⟩
def refs_6_0 : List CrossRef := [⟨"ACT-VI-1953", "body:2", "ACT-XLVII-1950", "6", "", 5, 10, "body"⟩]
def refs_6 : List CrossRef := refs_6_0
def target_6_missing_sec_expected_0 : List (String × String × String) := []
theorem target_6_missing_sec_0 : crossMissingSectionFaults target_6 refs_6_0 = target_6_missing_sec_expected_0 := by decide +kernel
theorem target_6_missing_sec : crossMissingSectionFaults target_6 refs_6 = target_6_missing_sec_expected_0 := target_6_missing_sec_0
def target_6_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_6_omitted_sec_0 : crossOmittedSectionFaults target_6 refs_6_0 = target_6_omitted_sec_expected_0 := by decide +kernel
theorem target_6_omitted_sec : crossOmittedSectionFaults target_6 refs_6 = target_6_omitted_sec_expected_0 := target_6_omitted_sec_0
def target_6_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_6_missing_sub_0 : crossMissingSubFaults target_6 refs_6_0 = target_6_missing_sub_expected_0 := by decide +kernel
theorem target_6_missing_sub : crossMissingSubFaults target_6 refs_6 = target_6_missing_sub_expected_0 := target_6_missing_sub_0
def target_6_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_6_omitted_sub_0 : crossOmittedSubFaults target_6 refs_6_0 = target_6_omitted_sub_expected_0 := by decide +kernel
theorem target_6_omitted_sub : crossOmittedSubFaults target_6 refs_6 = target_6_omitted_sub_expected_0 := target_6_omitted_sub_0
def target_7_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:wireless communication", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:wireless telegraphy apparatus", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .repealed, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩]
def target_7 : TargetDoc := ⟨"ACT-XVII-1933", target_7_sections⟩
def refs_7_0 : List CrossRef := [⟨"ACT-XXXII-1973", "body:13", "ACT-XVII-1933", "4", "", 3, 0, "body"⟩]
def refs_7 : List CrossRef := refs_7_0
def target_7_missing_sec_expected_0 : List (String × String × String) := []
theorem target_7_missing_sec_0 : crossMissingSectionFaults target_7 refs_7_0 = target_7_missing_sec_expected_0 := by decide +kernel
theorem target_7_missing_sec : crossMissingSectionFaults target_7 refs_7 = target_7_missing_sec_expected_0 := target_7_missing_sec_0
def target_7_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_7_omitted_sec_0 : crossOmittedSectionFaults target_7 refs_7_0 = target_7_omitted_sec_expected_0 := by decide +kernel
theorem target_7_omitted_sec : crossOmittedSectionFaults target_7 refs_7 = target_7_omitted_sec_expected_0 := target_7_omitted_sec_0
def target_7_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_7_missing_sub_0 : crossMissingSubFaults target_7 refs_7_0 = target_7_missing_sub_expected_0 := by decide +kernel
theorem target_7_missing_sub : crossMissingSubFaults target_7 refs_7 = target_7_missing_sub_expected_0 := target_7_missing_sub_0
def target_7_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_7_omitted_sub_0 : crossOmittedSubFaults target_7 refs_7_0 = target_7_omitted_sub_expected_0 := by decide +kernel
theorem target_7_omitted_sub : crossOmittedSubFaults target_7 refs_7 = target_7_omitted_sub_expected_0 := target_7_omitted_sub_0
def target_8_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"def:public servant", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩]⟩]
def target_8 : TargetDoc := ⟨"ACT-II-1947", target_8_sections⟩
def refs_8_0 : List CrossRef := [⟨"ACT-XL-1958", "body:6", "ACT-II-1947", "5", "", 4, 10, "body"⟩, ⟨"PK-UNDATED-RULES-OF-BUSINESS", "sch4:11", "ACT-II-1947", "5", "2", 4, 7, "body"⟩]
def refs_8 : List CrossRef := refs_8_0
def target_8_missing_sec_expected_0 : List (String × String × String) := []
theorem target_8_missing_sec_0 : crossMissingSectionFaults target_8 refs_8_0 = target_8_missing_sec_expected_0 := by decide +kernel
theorem target_8_missing_sec : crossMissingSectionFaults target_8 refs_8 = target_8_missing_sec_expected_0 := target_8_missing_sec_0
def target_8_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_8_omitted_sec_0 : crossOmittedSectionFaults target_8 refs_8_0 = target_8_omitted_sec_expected_0 := by decide +kernel
theorem target_8_omitted_sec : crossOmittedSectionFaults target_8 refs_8 = target_8_omitted_sec_expected_0 := target_8_omitted_sec_0
def target_8_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_8_missing_sub_0 : crossMissingSubFaults target_8 refs_8_0 = target_8_missing_sub_expected_0 := by decide +kernel
theorem target_8_missing_sub : crossMissingSubFaults target_8 refs_8 = target_8_missing_sub_expected_0 := target_8_missing_sub_0
def target_8_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_8_omitted_sub_0 : crossOmittedSubFaults target_8 refs_8_0 = target_8_omitted_sub_expected_0 := by decide +kernel
theorem target_8_omitted_sub : crossOmittedSubFaults target_8 refs_8 = target_8_omitted_sub_expected_0 := target_8_omitted_sub_0
def target_9_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Authority", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Advisory Council", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:article", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Board", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:certificate", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:Director-General", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Inspector", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:license", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:metrology", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:Pakistan standard", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:Pakistan Standards Institution", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"m", .inForce⟩, ⟨"def:process", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:product", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:quality", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:quality assurance", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:quality control", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:rules", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:standard", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:testing", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:training", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"1/v", .inForce⟩, ⟨"1/vi", .inForce⟩, ⟨"1/vii", .inForce⟩, ⟨"1/viii", .inForce⟩, ⟨"1/ix", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"2/xix", .inForce⟩, ⟨"2/xx", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"x", .inForce⟩, ⟨"xi", .inForce⟩, ⟨"xii", .inForce⟩, ⟨"xiii", .inForce⟩, ⟨"xiv", .inForce⟩, ⟨"xv", .inForce⟩, ⟨"xvi", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xvii", .inForce⟩, ⟨"xix", .inForce⟩, ⟨"xx", .inForce⟩, ⟨"xxi", .inForce⟩, ⟨"xxii", .inForce⟩, ⟨"xxiii", .inForce⟩, ⟨"xxiv", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, []⟩]
def target_9 : TargetDoc := ⟨"ACT-VI-1996", target_9_sections⟩
def refs_9_0 : List CrossRef := [⟨"ACT-XLIII-2023", "body:2", "ACT-VI-1996", "15", "", 14, 12, "body"⟩, ⟨"ACT-XLIII-2023", "body:2", "ACT-VI-1996", "3", "", 2, 3, "body"⟩]
def refs_9 : List CrossRef := refs_9_0
def target_9_missing_sec_expected_0 : List (String × String × String) := []
theorem target_9_missing_sec_0 : crossMissingSectionFaults target_9 refs_9_0 = target_9_missing_sec_expected_0 := by decide +kernel
theorem target_9_missing_sec : crossMissingSectionFaults target_9 refs_9 = target_9_missing_sec_expected_0 := target_9_missing_sec_0
def target_9_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_9_omitted_sec_0 : crossOmittedSectionFaults target_9 refs_9_0 = target_9_omitted_sec_expected_0 := by decide +kernel
theorem target_9_omitted_sec : crossOmittedSectionFaults target_9 refs_9 = target_9_omitted_sec_expected_0 := target_9_omitted_sec_0
def target_9_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_9_missing_sub_0 : crossMissingSubFaults target_9 refs_9_0 = target_9_missing_sub_expected_0 := by decide +kernel
theorem target_9_missing_sub : crossMissingSubFaults target_9 refs_9 = target_9_missing_sub_expected_0 := target_9_missing_sub_0
def target_9_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_9_omitted_sub_0 : crossOmittedSubFaults target_9 refs_9_0 = target_9_omitted_sub_expected_0 := by decide +kernel
theorem target_9_omitted_sub : crossOmittedSubFaults target_9 refs_9 = target_9_omitted_sub_expected_0 := target_9_omitted_sub_0
def target_10_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:Controller-General", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:dealer", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:essential commodity", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:importer", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:notified order", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:producer", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/a", .inForce⟩, ⟨"2A/b", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "6A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"sch1", "partI", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩]⟩,
   ⟨"sch1", "partI/1", .inForce, []⟩,
   ⟨"sch1", "partI/2", .inForce, []⟩,
   ⟨"sch1", "partI/3", .inForce, []⟩,
   ⟨"sch1", "partI/4", .inForce, []⟩,
   ⟨"sch1", "partI/5", .inForce, []⟩,
   ⟨"sch1", "partI/6", .inForce, []⟩,
   ⟨"sch1", "partI/7", .inForce, []⟩,
   ⟨"sch1", "partI/8", .inForce, []⟩,
   ⟨"sch1", "partI/9", .inForce, []⟩,
   ⟨"sch1", "partI/10", .inForce, []⟩,
   ⟨"sch1", "partI/11", .inForce, []⟩,
   ⟨"sch1", "partI/12", .inForce, []⟩,
   ⟨"sch1", "partI/13", .inForce, []⟩,
   ⟨"sch1", "partI/14", .inForce, []⟩,
   ⟨"sch1", "partI/15", .inForce, []⟩,
   ⟨"sch1", "partII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "partII/1", .inForce, []⟩,
   ⟨"sch1", "partII/2", .inForce, []⟩,
   ⟨"sch1", "partIII", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩, ⟨"13", .inForce⟩, ⟨"14", .inForce⟩, ⟨"15", .inForce⟩, ⟨"16", .inForce⟩, ⟨"17", .inForce⟩, ⟨"18", .inForce⟩, ⟨"19", .inForce⟩, ⟨"20", .inForce⟩, ⟨"21", .inForce⟩, ⟨"22", .inForce⟩, ⟨"23", .inForce⟩, ⟨"24", .inForce⟩, ⟨"25", .inForce⟩, ⟨"26", .inForce⟩, ⟨"27", .inForce⟩, ⟨"28", .inForce⟩, ⟨"29", .inForce⟩, ⟨"30", .inForce⟩, ⟨"31", .inForce⟩, ⟨"32", .inForce⟩, ⟨"33", .inForce⟩]⟩,
   ⟨"sch1", "partIII/1", .inForce, []⟩,
   ⟨"sch1", "partIII/2", .inForce, []⟩,
   ⟨"sch1", "partIII/3", .inForce, []⟩,
   ⟨"sch1", "partIII/4", .inForce, []⟩,
   ⟨"sch1", "partIII/5", .inForce, []⟩,
   ⟨"sch1", "partIII/6", .inForce, []⟩,
   ⟨"sch1", "partIII/7", .inForce, []⟩,
   ⟨"sch1", "partIII/8", .inForce, []⟩,
   ⟨"sch1", "partIII/9", .inForce, []⟩,
   ⟨"sch1", "partIII/10", .inForce, []⟩,
   ⟨"sch1", "partIII/11", .inForce, []⟩,
   ⟨"sch1", "partIII/12", .inForce, []⟩,
   ⟨"sch1", "partIII/13", .inForce, []⟩,
   ⟨"sch1", "partIII/14", .inForce, []⟩,
   ⟨"sch1", "partIII/15", .inForce, []⟩,
   ⟨"sch1", "partIII/16", .inForce, []⟩,
   ⟨"sch1", "partIII/17", .inForce, []⟩,
   ⟨"sch1", "partIII/18", .inForce, []⟩,
   ⟨"sch1", "partIII/19", .inForce, []⟩,
   ⟨"sch1", "partIII/20", .inForce, []⟩,
   ⟨"sch1", "partIII/21", .inForce, []⟩,
   ⟨"sch1", "partIII/22", .inForce, []⟩,
   ⟨"sch1", "partIII/23", .inForce, []⟩,
   ⟨"sch1", "partIII/24", .inForce, []⟩,
   ⟨"sch1", "partIII/25", .inForce, []⟩,
   ⟨"sch1", "partIII/26", .inForce, []⟩,
   ⟨"sch1", "partIII/27", .inForce, []⟩,
   ⟨"sch1", "partIII/28", .inForce, []⟩,
   ⟨"sch1", "partIII/29", .inForce, []⟩,
   ⟨"sch1", "partIII/30", .inForce, []⟩,
   ⟨"sch1", "partIII/31", .inForce, []⟩,
   ⟨"sch1", "partIII/32", .inForce, []⟩,
   ⟨"sch1", "partIII/33", .inForce, []⟩]
def target_10 : TargetDoc := ⟨"ACT-XXIX-1977", target_10_sections⟩
def refs_10_0 : List CrossRef := [⟨"ORD-XXV-1961", "body:4", "ACT-XXIX-1977", "3", "", 2, 12, "body"⟩]
def refs_10 : List CrossRef := refs_10_0
def target_10_missing_sec_expected_0 : List (String × String × String) := []
theorem target_10_missing_sec_0 : crossMissingSectionFaults target_10 refs_10_0 = target_10_missing_sec_expected_0 := by decide +kernel
theorem target_10_missing_sec : crossMissingSectionFaults target_10 refs_10 = target_10_missing_sec_expected_0 := target_10_missing_sec_0
def target_10_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_10_omitted_sec_0 : crossOmittedSectionFaults target_10 refs_10_0 = target_10_omitted_sec_expected_0 := by decide +kernel
theorem target_10_omitted_sec : crossOmittedSectionFaults target_10 refs_10 = target_10_omitted_sec_expected_0 := target_10_omitted_sec_0
def target_10_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_10_missing_sub_0 : crossMissingSubFaults target_10 refs_10_0 = target_10_missing_sub_expected_0 := by decide +kernel
theorem target_10_missing_sub : crossMissingSubFaults target_10 refs_10 = target_10_missing_sub_expected_0 := target_10_missing_sub_0
def target_10_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_10_omitted_sub_0 : crossOmittedSubFaults target_10 refs_10_0 = target_10_omitted_sub_expected_0 := by decide +kernel
theorem target_10_omitted_sub : crossOmittedSubFaults target_10 refs_10 = target_10_omitted_sub_expected_0 := target_10_omitted_sub_0
def target_11_sections : List Section :=
  [⟨"body", "92", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "93", .inForce, [⟨"a", .inForce⟩, ⟨"def:authorised insurer", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:certificate of insurance", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/vi", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/c/ii", .inForce⟩, ⟨"1/c/iii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/b/i", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/d/ii", .inForce⟩, ⟨"2/d/iii", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "97", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩]⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "100", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "102", .inForce, []⟩,
   ⟨"body", "103", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "104", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "105", .inForce, []⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2A/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "108", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/cc", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "109", .inForce, []⟩,
   ⟨"body", "110", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "111", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/j", .inForce⟩]⟩,
   ⟨"body", "125", .inForce, []⟩]
def target_11 : TargetDoc := ⟨"ACT-IV-1939", target_11_sections⟩
def refs_11_0 : List CrossRef := [⟨"ORD-XIX-1965", "body:67", "ACT-IV-1939", "95", "", 3, 16, "body"⟩]
def refs_11 : List CrossRef := refs_11_0
def target_11_missing_sec_expected_0 : List (String × String × String) := []
theorem target_11_missing_sec_0 : crossMissingSectionFaults target_11 refs_11_0 = target_11_missing_sec_expected_0 := by decide +kernel
theorem target_11_missing_sec : crossMissingSectionFaults target_11 refs_11 = target_11_missing_sec_expected_0 := target_11_missing_sec_0
def target_11_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_11_omitted_sec_0 : crossOmittedSectionFaults target_11 refs_11_0 = target_11_omitted_sec_expected_0 := by decide +kernel
theorem target_11_omitted_sec : crossOmittedSectionFaults target_11 refs_11 = target_11_omitted_sec_expected_0 := target_11_omitted_sec_0
def target_11_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_11_missing_sub_0 : crossMissingSubFaults target_11 refs_11_0 = target_11_missing_sub_expected_0 := by decide +kernel
theorem target_11_missing_sub : crossMissingSubFaults target_11 refs_11 = target_11_missing_sub_expected_0 := target_11_missing_sub_0
def target_11_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_11_omitted_sub_0 : crossOmittedSubFaults target_11 refs_11_0 = target_11_omitted_sub_expected_0 := by decide +kernel
theorem target_11_omitted_sub : crossOmittedSubFaults target_11 refs_11 = target_11_omitted_sub_expected_0 := target_11_omitted_sub_0
def target_12_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"def:classification firing", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:classification range", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:field firing", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:notified area", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩]
def target_12 : TargetDoc := ⟨"ACT-V-1938", target_12_sections⟩
def refs_12_0 : List CrossRef := [⟨"ORD-XIX-1965", "body:75", "ACT-V-1938", "2", "1", 1, 0, "body"⟩]
def refs_12 : List CrossRef := refs_12_0
def target_12_missing_sec_expected_0 : List (String × String × String) := []
theorem target_12_missing_sec_0 : crossMissingSectionFaults target_12 refs_12_0 = target_12_missing_sec_expected_0 := by decide +kernel
theorem target_12_missing_sec : crossMissingSectionFaults target_12 refs_12 = target_12_missing_sec_expected_0 := target_12_missing_sec_0
def target_12_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_12_omitted_sec_0 : crossOmittedSectionFaults target_12 refs_12_0 = target_12_omitted_sec_expected_0 := by decide +kernel
theorem target_12_omitted_sec : crossOmittedSectionFaults target_12 refs_12 = target_12_omitted_sec_expected_0 := target_12_omitted_sec_0
def target_12_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_12_missing_sub_0 : crossMissingSubFaults target_12 refs_12_0 = target_12_missing_sub_expected_0 := by decide +kernel
theorem target_12_missing_sub : crossMissingSubFaults target_12 refs_12 = target_12_missing_sub_expected_0 := target_12_missing_sub_0
def target_12_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_12_omitted_sub_0 : crossOmittedSubFaults target_12 refs_12_0 = target_12_omitted_sub_expected_0 := by decide +kernel
theorem target_12_omitted_sub : crossOmittedSubFaults target_12 refs_12 = target_12_omitted_sub_expected_0 := target_12_omitted_sub_0
def target_13_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:assignee", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:Controller", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:Convention application", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:Convention country", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:exclusive licence", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:invention", .inForce⟩, ⟨"j", .inForce⟩, ⟨"def:inventor", .inForce⟩, ⟨"k", .inForce⟩, ⟨"def:legal representative", .inForce⟩, ⟨"ka", .inForce⟩, ⟨"def:mail box", .inForce⟩, ⟨"l", .inForce⟩, ⟨"def:patent agent", .inForce⟩, ⟨"m", .inForce⟩, ⟨"n", .inForce⟩, ⟨"def:patent of addition", .inForce⟩, ⟨"o", .inForce⟩, ⟨"def:Patent Office", .inForce⟩, ⟨"p", .inForce⟩, ⟨"def:person", .inForce⟩, ⟨"q", .inForce⟩, ⟨"def:person interested", .inForce⟩, ⟨"r", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"s", .inForce⟩, ⟨"def:process", .inForce⟩, ⟨"t", .inForce⟩, ⟨"def:product", .inForce⟩, ⟨"u", .inForce⟩, ⟨"def:published", .inForce⟩, ⟨"v", .inForce⟩, ⟨"def:Register", .inForce⟩, ⟨"w", .inForce⟩, ⟨"def:rules", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2A", .inForce⟩, ⟨"2B", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/prov", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "19", .omitted, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/d", .inForce⟩, ⟨"4/e", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4A", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/f", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩]
def target_13_sections_1 : List Section :=
  [⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"l", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/iii", .inForce⟩, ⟨"1/iv", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"4/i", .inForce⟩, ⟨"4/ii", .inForce⟩, ⟨"4/iii", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩, ⟨"12", .inForce⟩]⟩,
   ⟨"body", "59", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/a/i", .inForce⟩, ⟨"2/a/ii", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/g", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, []⟩,
   ⟨"body", "73", .inForce, [⟨"expl", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, []⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, []⟩,
   ⟨"body", "79", .inForce, []⟩,
   ⟨"body", "80", .inForce, []⟩,
   ⟨"body", "81", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "82", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/expl", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "84", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_13_sections_2 : List Section :=
  [⟨"body", "85", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "86", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "87", .inForce, []⟩,
   ⟨"body", "88", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "89", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "90", .inForce, []⟩,
   ⟨"body", "91", .inForce, []⟩,
   ⟨"body", "92", .inForce, []⟩,
   ⟨"body", "93", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "94", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "95", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "96", .inForce, []⟩,
   ⟨"body", "97", .inForce, []⟩,
   ⟨"body", "98", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "99", .inForce, []⟩,
   ⟨"body", "100", .inForce, []⟩,
   ⟨"body", "101", .inForce, []⟩,
   ⟨"body", "103", .inForce, []⟩,
   ⟨"body", "104", .inForce, []⟩,
   ⟨"body", "105", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"2/v", .inForce⟩, ⟨"2/vi", .inForce⟩, ⟨"2/vii", .inForce⟩, ⟨"2/viii", .inForce⟩, ⟨"2/ix", .inForce⟩, ⟨"2/x", .inForce⟩, ⟨"2/xi", .inForce⟩, ⟨"2/xii", .inForce⟩, ⟨"2/xiii", .inForce⟩, ⟨"2/xiv", .inForce⟩, ⟨"2/xv", .inForce⟩, ⟨"2/xvi", .inForce⟩, ⟨"2/xvii", .inForce⟩, ⟨"2/xviii", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "106", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "107", .inForce, []⟩,
   ⟨"body", "108", .inForce, []⟩]
def target_13_sections : List Section :=
  target_13_sections_0 ++ (target_13_sections_1 ++ (target_13_sections_2))
def target_13 : TargetDoc := ⟨"ORD-LXI-2000", target_13_sections⟩
def refs_13_0 : List CrossRef := [⟨"ORD-XLV-2000", "body:2", "ORD-LXI-2000", "3", "", 2, 2, "body"⟩]
def refs_13 : List CrossRef := refs_13_0
def target_13_missing_sec_expected_0 : List (String × String × String) := []
theorem target_13_missing_sec_0 : crossMissingSectionFaults target_13 refs_13_0 = target_13_missing_sec_expected_0 := by decide +kernel
theorem target_13_missing_sec : crossMissingSectionFaults target_13 refs_13 = target_13_missing_sec_expected_0 := target_13_missing_sec_0
def target_13_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_13_omitted_sec_0 : crossOmittedSectionFaults target_13 refs_13_0 = target_13_omitted_sec_expected_0 := by decide +kernel
theorem target_13_omitted_sec : crossOmittedSectionFaults target_13 refs_13 = target_13_omitted_sec_expected_0 := target_13_omitted_sec_0
def target_13_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_13_missing_sub_0 : crossMissingSubFaults target_13 refs_13_0 = target_13_missing_sub_expected_0 := by decide +kernel
theorem target_13_missing_sub : crossMissingSubFaults target_13 refs_13 = target_13_missing_sub_expected_0 := target_13_missing_sub_0
def target_13_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_13_omitted_sub_0 : crossOmittedSubFaults target_13 refs_13_0 = target_13_omitted_sub_expected_0 := by decide +kernel
theorem target_13_omitted_sub : crossOmittedSubFaults target_13 refs_13 = target_13_omitted_sub_expected_0 := target_13_omitted_sub_0
def target_14_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"def:telegraph", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:telegraph officer", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:message", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:telegraph line", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:post", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:telegraph authority", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:local authority", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:works", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "7A", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/prov", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "19A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "19B", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20A", .inForce, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "25A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25B", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "25C", .inForce, []⟩,
   ⟨"body", "25D", .inForce, []⟩,
   ⟨"body", "25E", .inForce, []⟩,
   ⟨"body", "25F", .inForce, []⟩,
   ⟨"body", "26", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "29A", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, []⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "34", .omitted, []⟩]
def target_14 : TargetDoc := ⟨"ACT-XIII-1885", target_14_sections⟩
def refs_14_0 : List CrossRef := [⟨"PK-UNDATED-RULES-OF-BUSINESS", "sch2:1", "ACT-XIII-1885", "5", "1/b", 4, 2, "body"⟩, ⟨"ACT-X-1992", "sch1:2", "ACT-XIII-1885", "25", "", 28, 3, "body"⟩, ⟨"ACT-XVII-1933", "body:5", "ACT-XIII-1885", "4", "", 3, 5, "body"⟩]
def refs_14 : List CrossRef := refs_14_0
def target_14_missing_sec_expected_0 : List (String × String × String) := []
theorem target_14_missing_sec_0 : crossMissingSectionFaults target_14 refs_14_0 = target_14_missing_sec_expected_0 := by decide +kernel
theorem target_14_missing_sec : crossMissingSectionFaults target_14 refs_14 = target_14_missing_sec_expected_0 := target_14_missing_sec_0
def target_14_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_14_omitted_sec_0 : crossOmittedSectionFaults target_14 refs_14_0 = target_14_omitted_sec_expected_0 := by decide +kernel
theorem target_14_omitted_sec : crossOmittedSectionFaults target_14 refs_14 = target_14_omitted_sec_expected_0 := target_14_omitted_sec_0
def target_14_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_14_missing_sub_0 : crossMissingSubFaults target_14 refs_14_0 = target_14_missing_sub_expected_0 := by decide +kernel
theorem target_14_missing_sub : crossMissingSubFaults target_14 refs_14 = target_14_missing_sub_expected_0 := target_14_missing_sub_0
def target_14_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_14_omitted_sub_0 : crossOmittedSubFaults target_14 refs_14_0 = target_14_omitted_sub_expected_0 := by decide +kernel
theorem target_14_omitted_sub : crossOmittedSubFaults target_14 refs_14 = target_14_omitted_sub_expected_0 := target_14_omitted_sub_0
def target_15_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:Federal Tax Ombudsman", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:Inspection Team", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:maladministration", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/i/a", .inForce⟩, ⟨"3/i/b", .inForce⟩, ⟨"3/i/c", .inForce⟩, ⟨"3/i/d", .inForce⟩, ⟨"3/ii", .inForce⟩, ⟨"3/iii", .inForce⟩, ⟨"3/iii/a", .inForce⟩, ⟨"3/iii/b", .inForce⟩, ⟨"3/iii/c", .inForce⟩, ⟨"3/iii/d", .inForce⟩, ⟨"3/iii/e", .inForce⟩, ⟨"3/iv", .inForce⟩, ⟨"3/v", .inForce⟩, ⟨"3/vi", .inForce⟩, ⟨"3/vii", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Office", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Relevant Legislation", .inForce⟩, ⟨"6/i", .inForce⟩, ⟨"6/ii", .inForce⟩, ⟨"6/iii", .inForce⟩, ⟨"6/iv", .inForce⟩, ⟨"6/v", .inForce⟩, ⟨"6/vi", .inForce⟩, ⟨"6/vii", .inForce⟩, ⟨"6/viii", .inForce⟩, ⟨"6/ix", .inForce⟩, ⟨"6/x", .inForce⟩, ⟨"6/xi", .inForce⟩, ⟨"6/xii", .inForce⟩, ⟨"6/xiii", .inForce⟩, ⟨"6/xiv", .inForce⟩, ⟨"7", .inForce⟩, ⟨"def:Revenue Division", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:Staff Member", .inForce⟩, ⟨"9", .inForce⟩, ⟨"def:Standing or Advisory Committee", .inForce⟩, ⟨"10", .inForce⟩, ⟨"def:Tax Employee", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"9", .inForce⟩, ⟨"10", .inForce⟩, ⟨"11", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩]
def target_15 : TargetDoc := ⟨"ORD-XXXV-2000", target_15_sections⟩
def refs_15_0 : List CrossRef := [⟨"PK-UNDATED-RULES-OF-BUSINESS", "sch4:36B", "ORD-XXXV-2000", "32", "", 31, 0, "body"⟩]
def refs_15 : List CrossRef := refs_15_0
def target_15_missing_sec_expected_0 : List (String × String × String) := []
theorem target_15_missing_sec_0 : crossMissingSectionFaults target_15 refs_15_0 = target_15_missing_sec_expected_0 := by decide +kernel
theorem target_15_missing_sec : crossMissingSectionFaults target_15 refs_15 = target_15_missing_sec_expected_0 := target_15_missing_sec_0
def target_15_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_15_omitted_sec_0 : crossOmittedSectionFaults target_15 refs_15_0 = target_15_omitted_sec_expected_0 := by decide +kernel
theorem target_15_omitted_sec : crossOmittedSectionFaults target_15 refs_15 = target_15_omitted_sec_expected_0 := target_15_omitted_sec_0
def target_15_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_15_missing_sub_0 : crossMissingSubFaults target_15 refs_15_0 = target_15_missing_sub_expected_0 := by decide +kernel
theorem target_15_missing_sub : crossMissingSubFaults target_15 refs_15 = target_15_missing_sub_expected_0 := target_15_missing_sub_0
def target_15_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_15_omitted_sub_0 : crossOmittedSubFaults target_15 refs_15_0 = target_15_omitted_sub_expected_0 := by decide +kernel
theorem target_15_omitted_sub : crossOmittedSubFaults target_15 refs_15 = target_15_omitted_sub_expected_0 := target_15_omitted_sub_0
def target_16_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, [⟨"def:depositor", .inForce⟩, ⟨"def:deposit", .inForce⟩, ⟨"def:Secretary", .inForce⟩, ⟨"def:minor", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "9", .omitted, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .omitted, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩]
def target_16 : TargetDoc := ⟨"ACT-V-1873", target_16_sections⟩
def refs_16_0 : List CrossRef := [⟨"ACT-II-1899", "sch1:2", "ACT-V-1873", "6", "", 5, 0, "body"⟩]
def refs_16 : List CrossRef := refs_16_0
def target_16_missing_sec_expected_0 : List (String × String × String) := []
theorem target_16_missing_sec_0 : crossMissingSectionFaults target_16 refs_16_0 = target_16_missing_sec_expected_0 := by decide +kernel
theorem target_16_missing_sec : crossMissingSectionFaults target_16 refs_16 = target_16_missing_sec_expected_0 := target_16_missing_sec_0
def target_16_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_16_omitted_sec_0 : crossOmittedSectionFaults target_16 refs_16_0 = target_16_omitted_sec_expected_0 := by decide +kernel
theorem target_16_omitted_sec : crossOmittedSectionFaults target_16 refs_16 = target_16_omitted_sec_expected_0 := target_16_omitted_sec_0
def target_16_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_16_missing_sub_0 : crossMissingSubFaults target_16 refs_16_0 = target_16_missing_sub_expected_0 := by decide +kernel
theorem target_16_missing_sub : crossMissingSubFaults target_16 refs_16 = target_16_missing_sub_expected_0 := target_16_missing_sub_0
def target_16_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_16_omitted_sub_0 : crossOmittedSubFaults target_16 refs_16_0 = target_16_omitted_sub_expected_0 := by decide +kernel
theorem target_16_omitted_sub : crossOmittedSubFaults target_16 refs_16 = target_16_omitted_sub_expected_0 := target_16_omitted_sub_0
def target_17_sections : List Section :=
  [⟨"body", "1", .inForce, []⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "13A", .inForce, []⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .repealed, []⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, []⟩,
   ⟨"body", "26", .inForce, []⟩]
def target_17 : TargetDoc := ⟨"ACT-III-1872", target_17_sections⟩
def refs_17_0 : List CrossRef := [⟨"ACT-XXXIX-1925", "body:33A", "ACT-III-1872", "24", "", 24, 0, "body"⟩]
def refs_17 : List CrossRef := refs_17_0
def target_17_missing_sec_expected_0 : List (String × String × String) := []
theorem target_17_missing_sec_0 : crossMissingSectionFaults target_17 refs_17_0 = target_17_missing_sec_expected_0 := by decide +kernel
theorem target_17_missing_sec : crossMissingSectionFaults target_17 refs_17 = target_17_missing_sec_expected_0 := target_17_missing_sec_0
def target_17_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_17_omitted_sec_0 : crossOmittedSectionFaults target_17 refs_17_0 = target_17_omitted_sec_expected_0 := by decide +kernel
theorem target_17_omitted_sec : crossOmittedSectionFaults target_17 refs_17 = target_17_omitted_sec_expected_0 := target_17_omitted_sec_0
def target_17_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_17_missing_sub_0 : crossMissingSubFaults target_17 refs_17_0 = target_17_missing_sub_expected_0 := by decide +kernel
theorem target_17_missing_sub : crossMissingSubFaults target_17 refs_17 = target_17_missing_sub_expected_0 := target_17_missing_sub_0
def target_17_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_17_omitted_sub_0 : crossOmittedSubFaults target_17 refs_17_0 = target_17_omitted_sub_expected_0 := by decide +kernel
theorem target_17_omitted_sub : crossOmittedSubFaults target_17 refs_17 = target_17_omitted_sub_expected_0 := target_17_omitted_sub_0
def target_18_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:assets", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:exempted person", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:the Government", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:Pakistani Christian", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:letters of administration", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:next-of-kin", .inForce⟩, ⟨"7", .omitted⟩, ⟨"8", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"9", .omitted⟩, ⟨"10", .omitted⟩, ⟨"11", .omitted⟩, ⟨"12", .omitted⟩, ⟨"13", .omitted⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, []⟩,
   ⟨"body", "5", .inForce, [⟨"a", .inForce⟩]⟩,
   ⟨"body", "6", .omitted, []⟩,
   ⟨"body", "7", .inForce, []⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"b", .inForce⟩]⟩,
   ⟨"body", "15", .omitted, []⟩,
   ⟨"body", "16", .omitted, []⟩,
   ⟨"body", "17", .inForce, [⟨"c", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "19", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"d", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"prov", .inForce⟩, ⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "33", .inForce, []⟩,
   ⟨"body", "34", .inForce, [⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩]⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"f", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, []⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, []⟩,
   ⟨"body", "48", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"2/f", .inForce⟩, ⟨"2/ff", .omitted⟩, ⟨"2/g", .inForce⟩, ⟨"2/h", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, []⟩,
   ⟨"body", "52", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "53", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩]⟩,
   ⟨"body", "55", .inForce, [⟨"1", .inForce⟩, ⟨"2", .omitted⟩]⟩,
   ⟨"body", "56", .inForce, []⟩,
   ⟨"body", "57", .inForce, []⟩,
   ⟨"body", "58", .omitted, []⟩,
   ⟨"body", "59", .inForce, []⟩,
   ⟨"body", "59A", .omitted, []⟩,
   ⟨"body", "60", .omitted, []⟩]
def target_18 : TargetDoc := ⟨"ACT-III-1913", target_18_sections⟩
def refs_18_0 : List CrossRef := [⟨"ACT-XXXIX-1925", "body:214", "ACT-III-1913", "31", "", 30, 3, "body"⟩, ⟨"ACT-XXXIX-1925", "body:214", "ACT-III-1913", "32", "", 31, 1, "body"⟩]
def refs_18 : List CrossRef := refs_18_0
def target_18_missing_sec_expected_0 : List (String × String × String) := []
theorem target_18_missing_sec_0 : crossMissingSectionFaults target_18 refs_18_0 = target_18_missing_sec_expected_0 := by decide +kernel
theorem target_18_missing_sec : crossMissingSectionFaults target_18 refs_18 = target_18_missing_sec_expected_0 := target_18_missing_sec_0
def target_18_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_18_omitted_sec_0 : crossOmittedSectionFaults target_18 refs_18_0 = target_18_omitted_sec_expected_0 := by decide +kernel
theorem target_18_omitted_sec : crossOmittedSectionFaults target_18 refs_18 = target_18_omitted_sec_expected_0 := target_18_omitted_sec_0
def target_18_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_18_missing_sub_0 : crossMissingSubFaults target_18 refs_18_0 = target_18_missing_sub_expected_0 := by decide +kernel
theorem target_18_missing_sub : crossMissingSubFaults target_18 refs_18 = target_18_missing_sub_expected_0 := target_18_missing_sub_0
def target_18_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_18_omitted_sub_0 : crossOmittedSubFaults target_18 refs_18_0 = target_18_omitted_sub_expected_0 := by decide +kernel
theorem target_18_omitted_sub : crossOmittedSubFaults target_18 refs_18 = target_18_omitted_sub_expected_0 := target_18_omitted_sub_0
def target_19_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"a/i", .inForce⟩, ⟨"a/ii", .inForce⟩, ⟨"a/iii", .inForce⟩, ⟨"a/iv", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:association", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:secession of a part of the territory of Pakistan from the Federation", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Tribunal", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:anti-national association", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"5/d", .inForce⟩, ⟨"5/e", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/expl", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"8", .inForce⟩, ⟨"8/a", .inForce⟩, ⟨"8/b", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"body", "11", .inForce, []⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, []⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩]
def target_19 : TargetDoc := ⟨"ACT-VII-1974", target_19_sections⟩
def refs_19_0 : List CrossRef := [⟨"ACT-X-1992", "sch1:7", "ACT-VII-1974", "13", "1", 12, 0, "body"⟩]
def refs_19 : List CrossRef := refs_19_0
def target_19_missing_sec_expected_0 : List (String × String × String) := []
theorem target_19_missing_sec_0 : crossMissingSectionFaults target_19 refs_19_0 = target_19_missing_sec_expected_0 := by decide +kernel
theorem target_19_missing_sec : crossMissingSectionFaults target_19 refs_19 = target_19_missing_sec_expected_0 := target_19_missing_sec_0
def target_19_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_19_omitted_sec_0 : crossOmittedSectionFaults target_19 refs_19_0 = target_19_omitted_sec_expected_0 := by decide +kernel
theorem target_19_omitted_sec : crossOmittedSectionFaults target_19 refs_19 = target_19_omitted_sec_expected_0 := target_19_omitted_sec_0
def target_19_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_19_missing_sub_0 : crossMissingSubFaults target_19 refs_19_0 = target_19_missing_sub_expected_0 := by decide +kernel
theorem target_19_missing_sub : crossMissingSubFaults target_19 refs_19 = target_19_missing_sub_expected_0 := target_19_missing_sub_0
def target_19_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_19_omitted_sub_0 : crossOmittedSubFaults target_19 refs_19_0 = target_19_omitted_sub_expected_0 := by decide +kernel
theorem target_19_omitted_sub : crossOmittedSubFaults target_19 refs_19 = target_19_omitted_sub_expected_0 := target_19_omitted_sub_0
def target_20_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iia", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"vii", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"viia", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"viii", .inForce⟩, ⟨"viii/a", .inForce⟩, ⟨"viii/b", .inForce⟩, ⟨"viii/c", .inForce⟩, ⟨"viii/d", .inForce⟩, ⟨"viii/e", .inForce⟩, ⟨"viii/f", .inForce⟩, ⟨"ix", .inForce⟩, ⟨"ix/a", .inForce⟩, ⟨"ix/b", .inForce⟩, ⟨"ix/c", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .repealed, []⟩]
def target_20 : TargetDoc := ⟨"ACT-VIII-1939", target_20_sections⟩
def refs_20_0 : List CrossRef := [⟨"ACT-XXXV-1964", "body:14", "ACT-VIII-1939", "2", "", 1, 22, "body"⟩]
def refs_20 : List CrossRef := refs_20_0
def target_20_missing_sec_expected_0 : List (String × String × String) := []
theorem target_20_missing_sec_0 : crossMissingSectionFaults target_20 refs_20_0 = target_20_missing_sec_expected_0 := by decide +kernel
theorem target_20_missing_sec : crossMissingSectionFaults target_20 refs_20 = target_20_missing_sec_expected_0 := target_20_missing_sec_0
def target_20_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_20_omitted_sec_0 : crossOmittedSectionFaults target_20 refs_20_0 = target_20_omitted_sec_expected_0 := by decide +kernel
theorem target_20_omitted_sec : crossOmittedSectionFaults target_20 refs_20 = target_20_omitted_sec_expected_0 := target_20_omitted_sec_0
def target_20_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_20_missing_sub_0 : crossMissingSubFaults target_20 refs_20_0 = target_20_missing_sub_expected_0 := by decide +kernel
theorem target_20_missing_sub : crossMissingSubFaults target_20 refs_20 = target_20_missing_sub_expected_0 := target_20_missing_sub_0
def target_20_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_20_omitted_sub_0 : crossOmittedSubFaults target_20 refs_20_0 = target_20_omitted_sub_expected_0 := by decide +kernel
theorem target_20_omitted_sub : crossOmittedSubFaults target_20 refs_20 = target_20_omitted_sub_expected_0 := target_20_omitted_sub_0
def target_21_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"def:civil defence organization", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:continuance of hostilities", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"4", .inForce⟩, ⟨"def:gainfully occupied person", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:scheme", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:war injury", .inForce⟩, ⟨"6/a", .inForce⟩, ⟨"6/a/i", .inForce⟩, ⟨"6/a/ii", .inForce⟩, ⟨"6/a/iii", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/prov", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/b/i", .inForce⟩, ⟨"1/b/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "5A", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, []⟩]
def target_21 : TargetDoc := ⟨"ORD-VII-1941", target_21_sections⟩
def refs_21_0 : List CrossRef := [⟨"ACT-XXIII-1943", "body:2", "ORD-VII-1941", "2", "3", 1, 3, "body"⟩, ⟨"ACT-XXIII-1943", "body:7", "ORD-VII-1941", "2", "3", 1, 3, "body"⟩]
def refs_21 : List CrossRef := refs_21_0
def target_21_missing_sec_expected_0 : List (String × String × String) := []
theorem target_21_missing_sec_0 : crossMissingSectionFaults target_21 refs_21_0 = target_21_missing_sec_expected_0 := by decide +kernel
theorem target_21_missing_sec : crossMissingSectionFaults target_21 refs_21 = target_21_missing_sec_expected_0 := target_21_missing_sec_0
def target_21_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_21_omitted_sec_0 : crossOmittedSectionFaults target_21 refs_21_0 = target_21_omitted_sec_expected_0 := by decide +kernel
theorem target_21_omitted_sec : crossOmittedSectionFaults target_21 refs_21 = target_21_omitted_sec_expected_0 := target_21_omitted_sec_0
def target_21_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_21_missing_sub_0 : crossMissingSubFaults target_21 refs_21_0 = target_21_missing_sub_expected_0 := by decide +kernel
theorem target_21_missing_sub : crossMissingSubFaults target_21 refs_21 = target_21_missing_sub_expected_0 := target_21_missing_sub_0
def target_21_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_21_omitted_sub_0 : crossOmittedSubFaults target_21 refs_21_0 = target_21_omitted_sub_expected_0 := by decide +kernel
theorem target_21_omitted_sub : crossOmittedSubFaults target_21 refs_21 = target_21_omitted_sub_expected_0 := target_21_omitted_sub_0
def target_22_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, []⟩]
def target_22 : TargetDoc := ⟨"ACT-IX-1939", target_22_sections⟩
def refs_22_0 : List CrossRef := [⟨"ACT-V-1967", "body:9", "ACT-IX-1939", "3", "1", 2, 0, "body"⟩]
def refs_22 : List CrossRef := refs_22_0
def target_22_missing_sec_expected_0 : List (String × String × String) := []
theorem target_22_missing_sec_0 : crossMissingSectionFaults target_22 refs_22_0 = target_22_missing_sec_expected_0 := by decide +kernel
theorem target_22_missing_sec : crossMissingSectionFaults target_22 refs_22 = target_22_missing_sec_expected_0 := target_22_missing_sec_0
def target_22_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_22_omitted_sec_0 : crossOmittedSectionFaults target_22 refs_22_0 = target_22_omitted_sec_expected_0 := by decide +kernel
theorem target_22_omitted_sec : crossOmittedSectionFaults target_22 refs_22 = target_22_omitted_sec_expected_0 := target_22_omitted_sec_0
def target_22_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_22_missing_sub_0 : crossMissingSubFaults target_22 refs_22_0 = target_22_missing_sub_expected_0 := by decide +kernel
theorem target_22_missing_sub : crossMissingSubFaults target_22 refs_22 = target_22_missing_sub_expected_0 := target_22_missing_sub_0
def target_22_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_22_omitted_sub_0 : crossOmittedSubFaults target_22 refs_22_0 = target_22_omitted_sub_expected_0 := by decide +kernel
theorem target_22_omitted_sub : crossOmittedSubFaults target_22 refs_22 = target_22_omitted_sub_expected_0 := target_22_omitted_sub_0
def target_23_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "2", .repealed, []⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"def:minor", .inForce⟩, ⟨"2", .inForce⟩, ⟨"def:guardian", .inForce⟩, ⟨"3", .inForce⟩, ⟨"def:ward", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"def:the Court", .inForce⟩, ⟨"5/a", .inForce⟩, ⟨"5/b", .inForce⟩, ⟨"5/b/i", .inForce⟩, ⟨"5/b/ii", .inForce⟩, ⟨"5/c", .inForce⟩, ⟨"6", .inForce⟩, ⟨"def:Collector", .inForce⟩, ⟨"8", .inForce⟩, ⟨"def:prescribed", .inForce⟩]⟩,
   ⟨"body", "4A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "5", .omitted, []⟩,
   ⟨"body", "6", .inForce, []⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩]⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"1/k", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/a/i", .inForce⟩, ⟨"1/a/ii", .inForce⟩, ⟨"1/a/iii", .inForce⟩, ⟨"1/a/iv", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩]⟩,
   ⟨"body", "13", .inForce, []⟩,
   ⟨"body", "14", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "15", .inForce, [⟨"1", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "21", .inForce, []⟩,
   ⟨"body", "22", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "23", .inForce, []⟩,
   ⟨"body", "24", .inForce, []⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, []⟩,
   ⟨"body", "28", .inForce, []⟩,
   ⟨"body", "29", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩]⟩,
   ⟨"body", "34A", .inForce, []⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, [⟨"1", .inForce⟩]⟩,
   ⟨"body", "37", .inForce, []⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "39", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩, ⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "40", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, []⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, []⟩,
   ⟨"body", "45", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "46", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "47", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩, ⟨"j", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, []⟩,
   ⟨"body", "49", .inForce, []⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/ff", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/j", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .omitted, []⟩,
   ⟨"body", "52", .repealed, []⟩,
   ⟨"body", "53", .repealed, []⟩]
def target_23 : TargetDoc := ⟨"ACT-VIII-1890", target_23_sections⟩
def refs_23_0 : List CrossRef := [⟨"ORD-II-1962", "body:24", "ACT-VIII-1890", "7", "", 7, 5, "body"⟩, ⟨"ORD-II-1962", "body:24", "ACT-VIII-1890", "18", "", 18, 0, "body"⟩, ⟨"ORD-II-1962", "body:24", "ACT-VIII-1890", "42", "", 43, 0, "body"⟩]
def refs_23 : List CrossRef := refs_23_0
def target_23_missing_sec_expected_0 : List (String × String × String) := []
theorem target_23_missing_sec_0 : crossMissingSectionFaults target_23 refs_23_0 = target_23_missing_sec_expected_0 := by decide +kernel
theorem target_23_missing_sec : crossMissingSectionFaults target_23 refs_23 = target_23_missing_sec_expected_0 := target_23_missing_sec_0
def target_23_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_23_omitted_sec_0 : crossOmittedSectionFaults target_23 refs_23_0 = target_23_omitted_sec_expected_0 := by decide +kernel
theorem target_23_omitted_sec : crossOmittedSectionFaults target_23 refs_23 = target_23_omitted_sec_expected_0 := target_23_omitted_sec_0
def target_23_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_23_missing_sub_0 : crossMissingSubFaults target_23 refs_23_0 = target_23_missing_sub_expected_0 := by decide +kernel
theorem target_23_missing_sub : crossMissingSubFaults target_23 refs_23 = target_23_missing_sub_expected_0 := target_23_missing_sub_0
def target_23_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_23_omitted_sub_0 : crossOmittedSubFaults target_23 refs_23_0 = target_23_omitted_sub_expected_0 := by decide +kernel
theorem target_23_omitted_sub : crossOmittedSubFaults target_23 refs_23 = target_23_omitted_sub_expected_0 := target_23_omitted_sub_0
def target_24_sections : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"4/prov", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"a", .inForce⟩, ⟨"def:collective agreement", .inForce⟩, ⟨"b", .inForce⟩, ⟨"def:commercial establishment", .inForce⟩, ⟨"bb", .inForce⟩, ⟨"def:construction industry", .inForce⟩, ⟨"c", .inForce⟩, ⟨"def:employer", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩, ⟨"c/iii", .inForce⟩, ⟨"d", .inForce⟩, ⟨"def:go-slow", .inForce⟩, ⟨"e", .inForce⟩, ⟨"def:Government", .inForce⟩, ⟨"f", .inForce⟩, ⟨"def:industrial establishment", .inForce⟩, ⟨"f/i", .inForce⟩, ⟨"f/ii", .inForce⟩, ⟨"f/iii", .inForce⟩, ⟨"f/iv", .inForce⟩, ⟨"expl", .inForce⟩, ⟨"def:Contractor", .inForce⟩, ⟨"f/v", .inForce⟩, ⟨"g", .inForce⟩, ⟨"def:Standing Orders", .inForce⟩, ⟨"h", .inForce⟩, ⟨"def:trade union", .inForce⟩, ⟨"i", .inForce⟩, ⟨"def:workman", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, []⟩,
   ⟨"body", "4", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, []⟩,
   ⟨"body", "6", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"3", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "7A", .omitted, []⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, []⟩,
   ⟨"body", "10", .inForce, []⟩,
   ⟨"sch1", "1", .inForce, [⟨"a", .inForce⟩, ⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/b", .inForce⟩, ⟨"6/c", .inForce⟩, ⟨"6/d", .inForce⟩, ⟨"6/e", .inForce⟩, ⟨"6/f", .inForce⟩, ⟨"6/g", .inForce⟩]⟩,
   ⟨"sch1", "2", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "2A", .inForce, []⟩,
   ⟨"sch1", "3", .inForce, []⟩,
   ⟨"sch1", "4", .inForce, []⟩,
   ⟨"sch1", "5", .inForce, []⟩,
   ⟨"sch1", "6", .inForce, []⟩,
   ⟨"sch1", "7", .inForce, []⟩,
   ⟨"sch1", "8", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .omitted⟩, ⟨"4", .omitted⟩]⟩,
   ⟨"sch1", "9", .omitted, []⟩,
   ⟨"sch1", "10", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "10A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "10B", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "10C", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/expl", .inForce⟩, ⟨"4/a", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩]⟩,
   ⟨"sch1", "11", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"sch1", "11A", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"sch1", "12", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"6/prov", .inForce⟩, ⟨"7", .inForce⟩, ⟨"7/g", .inForce⟩, ⟨"7/prov", .inForce⟩, ⟨"9", .inForce⟩, ⟨"9/expl", .inForce⟩]⟩,
   ⟨"sch1", "13", .inForce, []⟩,
   ⟨"sch1", "14", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "14A", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"sch1", "15", .inForce, [⟨"1", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"1/ii", .inForce⟩, ⟨"1/ii/a", .inForce⟩, ⟨"1/ii/b", .inForce⟩, ⟨"1/ii/c", .inForce⟩, ⟨"1/ii/d", .inForce⟩, ⟨"1/ii/e", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/i", .inForce⟩, ⟨"2/ii", .inForce⟩, ⟨"2/iii", .inForce⟩, ⟨"2/iv", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/a", .inForce⟩, ⟨"3/b", .inForce⟩, ⟨"3/c", .inForce⟩, ⟨"3/d", .inForce⟩, ⟨"3/e", .inForce⟩, ⟨"3/f", .inForce⟩, ⟨"3/g", .inForce⟩, ⟨"3/h", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/j", .inForce⟩, ⟨"3/k", .inForce⟩, ⟨"3/l", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/prov", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"sch1", "16", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"sch1", "17", .omitted, []⟩,
   ⟨"sch1", "18", .omitted, []⟩,
   ⟨"sch1", "19", .inForce, []⟩,
   ⟨"sch1", "20", .inForce, []⟩]
def target_24 : TargetDoc := ⟨"ORD-VI-1968", target_24_sections⟩
def refs_24_0 : List CrossRef := [⟨"PK-1969-WEST-PAKISTAN-SHOPS-AND-ESTABLISHMENTS-ORDINANCE-1969", "body:18", "ORD-VI-1968", "2", "b", 1, 2, "body"⟩]
def refs_24 : List CrossRef := refs_24_0
def target_24_missing_sec_expected_0 : List (String × String × String) := []
theorem target_24_missing_sec_0 : crossMissingSectionFaults target_24 refs_24_0 = target_24_missing_sec_expected_0 := by decide +kernel
theorem target_24_missing_sec : crossMissingSectionFaults target_24 refs_24 = target_24_missing_sec_expected_0 := target_24_missing_sec_0
def target_24_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_24_omitted_sec_0 : crossOmittedSectionFaults target_24 refs_24_0 = target_24_omitted_sec_expected_0 := by decide +kernel
theorem target_24_omitted_sec : crossOmittedSectionFaults target_24 refs_24 = target_24_omitted_sec_expected_0 := target_24_omitted_sec_0
def target_24_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_24_missing_sub_0 : crossMissingSubFaults target_24 refs_24_0 = target_24_missing_sub_expected_0 := by decide +kernel
theorem target_24_missing_sub : crossMissingSubFaults target_24 refs_24 = target_24_missing_sub_expected_0 := target_24_missing_sub_0
def target_24_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_24_omitted_sub_0 : crossOmittedSubFaults target_24 refs_24_0 = target_24_omitted_sub_expected_0 := by decide +kernel
theorem target_24_omitted_sub : crossOmittedSubFaults target_24 refs_24 = target_24_omitted_sub_expected_0 := target_24_omitted_sub_0
def target_25_sections_0 : List Section :=
  [⟨"body", "1", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "2", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"def:creditor", .inForce⟩, ⟨"def:debt", .inForce⟩, ⟨"def:debtor", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"def:District Court", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"def:prescribed", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"def:property", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"def:secured creditor", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"def:transfer of property", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "3", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "4", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "5", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "6", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"d/i", .inForce⟩, ⟨"d/ii", .inForce⟩, ⟨"d/iii", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"expl", .inForce⟩]⟩,
   ⟨"body", "7", .inForce, [⟨"expl", .inForce⟩]⟩,
   ⟨"body", "8", .inForce, []⟩,
   ⟨"body", "9", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "10", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "11", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "12", .inForce, []⟩,
   ⟨"body", "13", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/e/i", .inForce⟩, ⟨"1/e/ii", .inForce⟩, ⟨"1/e/iii", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/f/i", .inForce⟩, ⟨"1/f/ii", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩]⟩,
   ⟨"body", "14", .inForce, []⟩,
   ⟨"body", "15", .inForce, []⟩,
   ⟨"body", "16", .inForce, []⟩,
   ⟨"body", "17", .inForce, []⟩,
   ⟨"body", "18", .inForce, []⟩,
   ⟨"body", "19", .inForce, [⟨"1", .inForce⟩, ⟨"1/l", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "20", .inForce, []⟩,
   ⟨"body", "21", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"3/i", .inForce⟩, ⟨"3/ii", .inForce⟩]⟩,
   ⟨"body", "22", .inForce, []⟩,
   ⟨"body", "23", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "24", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "25", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "26", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "27", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "28", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "29", .inForce, []⟩,
   ⟨"body", "30", .inForce, []⟩,
   ⟨"body", "31", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "32", .inForce, []⟩,
   ⟨"body", "33", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "34", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "35", .inForce, []⟩,
   ⟨"body", "36", .inForce, []⟩,
   ⟨"body", "37", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "38", .inForce, []⟩,
   ⟨"body", "38", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩, ⟨"7", .inForce⟩]⟩,
   ⟨"body", "39", .inForce, []⟩,
   ⟨"body", "40", .inForce, []⟩,
   ⟨"body", "41", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩]⟩,
   ⟨"body", "42", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"1/g", .inForce⟩, ⟨"1/h", .inForce⟩, ⟨"1/i", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "43", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "44", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "45", .inForce, []⟩,
   ⟨"body", "46", .inForce, []⟩,
   ⟨"body", "47", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "48", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "49", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "50", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "51", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "52", .inForce, []⟩,
   ⟨"body", "53", .inForce, []⟩,
   ⟨"body", "54", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "54A", .inForce, []⟩,
   ⟨"body", "55", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "56", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩, ⟨"3/prov", .inForce⟩, ⟨"4", .inForce⟩, ⟨"4/b", .inForce⟩, ⟨"4/c", .inForce⟩, ⟨"5", .inForce⟩]⟩,
   ⟨"body", "57", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "58", .inForce, []⟩]
def target_25_sections_1 : List Section :=
  [⟨"body", "59", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"c", .inForce⟩, ⟨"d", .inForce⟩, ⟨"e", .inForce⟩, ⟨"f", .inForce⟩, ⟨"g", .inForce⟩, ⟨"h", .inForce⟩, ⟨"i", .inForce⟩]⟩,
   ⟨"body", "59A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "60", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "61", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩, ⟨"5", .inForce⟩, ⟨"6", .inForce⟩]⟩,
   ⟨"body", "62", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"1/d", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "63", .inForce, []⟩,
   ⟨"body", "64", .inForce, []⟩,
   ⟨"body", "65", .inForce, []⟩,
   ⟨"body", "66", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "67", .inForce, []⟩,
   ⟨"body", "67A", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "68", .inForce, [⟨"prov", .inForce⟩]⟩,
   ⟨"body", "69", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩, ⟨"b/i", .inForce⟩, ⟨"b/ii", .inForce⟩, ⟨"b/iii", .inForce⟩, ⟨"c", .inForce⟩, ⟨"c/i", .inForce⟩, ⟨"c/ii", .inForce⟩]⟩,
   ⟨"body", "70", .inForce, []⟩,
   ⟨"body", "71", .inForce, []⟩,
   ⟨"body", "72", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "73", .inForce, [⟨"1", .inForce⟩, ⟨"1/a", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/c", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "74", .inForce, [⟨"i", .inForce⟩, ⟨"ii", .inForce⟩, ⟨"iii", .inForce⟩, ⟨"iv", .inForce⟩, ⟨"v", .inForce⟩, ⟨"vi", .inForce⟩, ⟨"prov", .inForce⟩]⟩,
   ⟨"body", "75", .inForce, [⟨"1", .inForce⟩, ⟨"1/prov", .inForce⟩, ⟨"2", .inForce⟩, ⟨"3", .inForce⟩, ⟨"4", .inForce⟩]⟩,
   ⟨"body", "76", .inForce, []⟩,
   ⟨"body", "77", .inForce, []⟩,
   ⟨"body", "78", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/prov", .inForce⟩]⟩,
   ⟨"body", "79", .inForce, [⟨"1", .inForce⟩, ⟨"2", .inForce⟩, ⟨"2/a", .inForce⟩, ⟨"2/b", .inForce⟩, ⟨"2/c", .inForce⟩, ⟨"2/d", .inForce⟩, ⟨"2/e", .inForce⟩, ⟨"3", .inForce⟩]⟩,
   ⟨"body", "80", .inForce, [⟨"1", .inForce⟩, ⟨"1/b", .inForce⟩, ⟨"1/e", .inForce⟩, ⟨"1/f", .inForce⟩, ⟨"2", .inForce⟩]⟩,
   ⟨"body", "81", .inForce, []⟩,
   ⟨"body", "82", .inForce, [⟨"a", .inForce⟩, ⟨"b", .inForce⟩]⟩,
   ⟨"body", "83", .inForce, [⟨"2", .inForce⟩]⟩,
   ⟨"sch1", "27", .inForce, []⟩,
   ⟨"sch2", "26", .inForce, []⟩,
   ⟨"sch2", "28", .inForce, []⟩,
   ⟨"sch2", "34", .inForce, []⟩,
   ⟨"sch2", "39", .inForce, []⟩,
   ⟨"sch2", "42", .inForce, []⟩,
   ⟨"sch2", "66", .inForce, []⟩]
def target_25_sections : List Section :=
  target_25_sections_0 ++ (target_25_sections_1)
def target_25 : TargetDoc := ⟨"ACT-V-1920", target_25_sections⟩
def refs_25_0 : List CrossRef := [⟨"ACT-VIII-1923", "body:14", "ACT-V-1920", "61", "", 63, 8, "body"⟩]
def refs_25 : List CrossRef := refs_25_0
def target_25_missing_sec_expected_0 : List (String × String × String) := []
theorem target_25_missing_sec_0 : crossMissingSectionFaults target_25 refs_25_0 = target_25_missing_sec_expected_0 := by decide +kernel
theorem target_25_missing_sec : crossMissingSectionFaults target_25 refs_25 = target_25_missing_sec_expected_0 := target_25_missing_sec_0
def target_25_omitted_sec_expected_0 : List (String × String × String) := []
theorem target_25_omitted_sec_0 : crossOmittedSectionFaults target_25 refs_25_0 = target_25_omitted_sec_expected_0 := by decide +kernel
theorem target_25_omitted_sec : crossOmittedSectionFaults target_25 refs_25 = target_25_omitted_sec_expected_0 := target_25_omitted_sec_0
def target_25_missing_sub_expected_0 : List (String × String × String × String) := []
theorem target_25_missing_sub_0 : crossMissingSubFaults target_25 refs_25_0 = target_25_missing_sub_expected_0 := by decide +kernel
theorem target_25_missing_sub : crossMissingSubFaults target_25 refs_25 = target_25_missing_sub_expected_0 := target_25_missing_sub_0
def target_25_omitted_sub_expected_0 : List (String × String × String × String) := []
theorem target_25_omitted_sub_0 : crossOmittedSubFaults target_25 refs_25_0 = target_25_omitted_sub_expected_0 := by decide +kernel
theorem target_25_omitted_sub : crossOmittedSubFaults target_25 refs_25 = target_25_omitted_sub_expected_0 := target_25_omitted_sub_0
end PkLaw.Gen.Cross8

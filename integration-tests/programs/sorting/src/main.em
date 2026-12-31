package sorting

import emerge.platform.World
import emerge.std.io.StandardOut
import emerge.std.collections.{sort, sortWith}
import emerge.core.{Comparable, Comparator, NaturalOrder}

class Person {
    name: String = init
    age: UWord = init
}

// employees are in their natural order by age; employees of equal age are equal in that order
class Employee : Comparable<Employee> {
    name: String = init
    age: UWord = init

    override operator fn compareTo(self, borrow other: read Employee) -> S8 {
        if self.age < other.age {
            return -1
        }
        if self.age > other.age {
            return 1
        }
        return 0
    }
}

// persons in the order of the length of their names, ignoring age; equal lengths are equal in this order
class ByNameLength : Comparator<Person> {
    override fn compare(self, borrow a: read Person, borrow b: read Person) -> S8 {
        if a.name.size < b.name.size {
            return -1
        }
        if a.name.size > b.name.size {
            return 1
        }
        return 0
    }
}

// persons by age only, so that the stability of the sort is observable
class ByAge : Comparator<Person> {
    override fn compare(self, borrow a: read Person, borrow b: read Person) -> S8 {
        if a.age < b.age {
            return -1
        }
        if a.age > b.age {
            return 1
        }
        return 0
    }
}

fn intsToString(arr: read Array<S32>) -> String {
    var output = "["
    foreach x in arr {
        set output = output + x.toString() + " "
    }
    set output = output + "]"
    return output
}

fn main(world: mut World) {
    stdout = StandardOut.take(world)!!

    // natural order of numbers, in place
    ints: mut Array<S32> = [5, 3, 8, 1, 9, 2, 7]
    ints.sort()
    stdout.println(intsToString(ints))

    // negative numbers
    negs: mut Array<S32> = [-5, 3, -2, 0, -100]
    negs.sort()
    stdout.println(intsToString(negs))

    // unsigned
    unsigned: mut Array<UWord> = [30, 1, 500, 0]
    unsigned.sort()
    var uoutput = "["
    foreach u in unsigned {
        set uoutput = uoutput + u.toString() + " "
    }
    set uoutput = uoutput + "]"
    stdout.println(uoutput)

    // already sorted, reverse sorted, empty and single-element arrays
    sorted: mut Array<S32> = [1, 2, 3, 4, 5]
    sorted.sort()
    stdout.println(intsToString(sorted))

    reversed: mut Array<S32> = [5, 4, 3, 2, 1]
    reversed.sort()
    stdout.println(intsToString(reversed))

    empty: mut Array<S32> = []
    empty.sort()
    stdout.println("empty size: " + empty.size.toString())

    single: mut Array<S32> = [42]
    single.sort()
    stdout.println(intsToString(single))

    // own class instances, natural order by age then name
    employees: mut Array<Employee> = [Employee("charlie", 30), Employee("alice", 25), Employee("bob", 40), Employee("ana", 30)]
    employees.sort()
    var eoutput = ""
    foreach e in employees {
        set eoutput = eoutput + e.name + ":" + e.age.toString() + " "
    }
    stdout.println(eoutput)

    // a custom comparator: by name
    persons: mut Array<Person> = [Person("charlie", 30), Person("alice", 25), Person("bob", 40)]
    persons.sortWith(ByNameLength())
    var poutput = ""
    foreach p in persons {
        set poutput = poutput + p.name + " "
    }
    stdout.println(poutput)

    // the sort is stable: ana and al are equal in the order of ByAge and keep their relative order
    stab: mut Array<Person> = [Person("zoe", 30), Person("ana", 30), Person("xena", 10), Person("al", 30)]
    stab.sortWith(ByAge())
    var soutput = ""
    foreach p in stab {
        set soutput = soutput + p.name + " "
    }
    stdout.println(soutput)

    // the natural order comparator is a value in its own right
    ages: mut Array<Employee> = [Employee("peter", 50), Employee("anna", 20), Employee("mary", 30)]
    ages.sortWith(NaturalOrder::<Employee>())
    var aoutput = ""
    foreach e in ages {
        set aoutput = aoutput + e.name + ":" + e.age.toString() + " "
    }
    stdout.println(aoutput)
}
